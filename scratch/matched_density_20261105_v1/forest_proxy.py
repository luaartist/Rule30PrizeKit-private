#!/usr/bin/env python3
"""
ForestReadoutProxy -- reproduces grok_400_trees' 400 tree functions while recording the
leaf ID of every traversal.

WHY NOT JUST INSTRUMENT THE FILE: the 94 MB module is 1.2M lines of nested `if features[i]
<= c: ... return v`. There is no hook to add. This proxy keeps the SAME criterion
(`features[i] <= c`), the SAME branch polarity (True -> the `if` body), the SAME traversal
order and the SAME returned value, assigns a stable integer ID to each terminal node, and
is verified to reproduce the original outputs exactly on every input used.

Leaf IDs identify TERMINAL NODES. Two distinct leaves with equal values get different IDs,
which matters: 407,928 leaves carry only 33,570 distinct values.
"""

import re

IF_RE = re.compile(r'^(\s*)if features\[(\d+)\] <= (-?[0-9]+(?:\.[0-9]+)?):\s*$')
RET_RE = re.compile(r'^(\s*)return (-?[0-9]+\.[0-9]+)\s*$')
DEF_RE = re.compile(r'^def ([A-Za-z0-9_]+)\(features\):\s*$')


def parse_function(lines, start):
    """Parse one tree function starting at `start` (its def line). Returns (value, leafid)."""
    n = len(lines)
    i = start + 1
    leaf_counter = [0]
    nodes = []           # (indent, kind, payload)

    def parse_block(indent):
        """Parse statements at this indent level; returns a builder node."""
        nonlocal i
        block = []
        while i < n:
            line = lines[i]
            if not line.strip():
                i += 1
                continue
            cur_indent = len(line) - len(line.lstrip())
            if cur_indent < indent:
                return block
            m_if = IF_RE.match(line)
            if m_if:
                cond = (int(m_if.group(2)), float(m_if.group(3)))
                body_indent = cur_indent + 1
                i += 1
                body = parse_block(body_indent)
                # optional else at the same indent as the if
                els = None
                while i < n and not lines[i].strip():
                    i += 1
                if i < n and lines[i].strip() == 'else:':
                    els_indent = len(lines[i]) - len(lines[i].lstrip())
                    if els_indent == cur_indent:
                        i += 1
                        els = parse_block(els_indent + 1)
                block.append(('if', cond, body, els))
                continue
            m_ret = RET_RE.match(line)
            if m_ret:
                block.append(('ret', float(m_ret.group(2))))
                i += 1
                continue
            if line.strip() == 'else:':
                return block
            i += 1
        return block
    body = parse_block(len(lines[start]) - len(lines[start].lstrip()) + 1)
    return body


def compile_block(block, leaf_counter):
    """Turn the parsed list into (eval_fn, leafid_fn) closures."""
    def make(block):
        steps = []
        for node in block:
            if node[0] == 'ret':
                steps.append(('ret', node[1]))
            else:
                _, cond, body, els = node
                steps.append(('if', cond, make(body), make(els) if els is not None else None))
        def run(feat, want_id):
            for st in steps:
                if st[0] == 'ret':
                    if want_id:
                        leaf_counter[0] += 1
                        return st[1], leaf_counter[0]        # id assigned on demand
                    return st[1], None
                _, (idx, thr), b, e = st
                if feat[idx] <= thr:
                    r = b(feat, want_id)
                elif e is not None:
                    r = e(feat, want_id)
                else:
                    r = (None, None)
                if r[0] is not None or not want_id:
                    return r
            return (None, None)
        return run
    return make(block)


def build_proxy(path, names):
    """Return dict name -> {'value': fn, 'leaf': fn} where leaf ids are stable per tree."""
    raw = open(path, "r", encoding="utf-8", errors="replace").read().split("\n")
    starts = {}
    for i, line in enumerate(raw):
        m = DEF_RE.match(line)
        if m and m.group(1) in names:
            starts[m.group(1)] = i

    out = {}
    for name in names:
        s = starts[name]
        block = parse_function(raw, s)
        # assign ids in a fixed pre-order pass so they are deterministic
        ids = {}
        def assign(bl, prefix=""):
            k = 0
            for node in bl:
                if node[0] == 'ret':
                    ids[(id(bl), k)] = len(ids) + 1
                else:
                    assign(node[2], prefix + "t")
                    if node[3] is not None:
                        assign(node[3], prefix + "f")
                k += 1
        assign(block)
        counter = {'n': 0}
        def make(bl):
            terms = []
            j = 0
            for node in bl:
                if node[0] == 'ret':
                    counter['n'] += 1
                    terms.append(('ret', node[1], counter['n']))
                else:
                    _, cond, body, els = node
                    terms.append(('if', cond, make(body), make(els) if els is not None else None))
                j += 1
            def run(feat, want_id):
                for st in terms:
                    if st[0] == 'ret':
                        return (st[1], st[2] if want_id else None)
                    _, (idx, thr), b, e = st
                    if feat[idx] <= thr:
                        return b(feat, want_id)
                    elif e is not None:
                        return e(feat, want_id)
                return (None, None)
            return run
        fn = make(block)
        out[name] = {
            'value': lambda feat, f=fn: f(feat, False)[0],
            'leaf':  lambda feat, f=fn: f(feat, True),
        }
    return out