#!/usr/bin/env python3
"""
Sovereign Quantum Multiplexer - Secure Telemetry Dashboard
==========================================================
Replaces the Tkinter GUI.
Serves a local HTTP dashboard and a WebSocket telemetry bridge.
Connect to this via SSH Tunnel: ssh -L 8443:127.0.0.1:8443 root@server
"""

import os
import json
import hmac
import hashlib
import asyncio
import logging
import threading
from http.server import HTTPServer, SimpleHTTPRequestHandler
import websockets
import zmq
import zmq.asyncio

logging.basicConfig(level=logging.INFO, format='%(asctime)s - %(levelname)s - %(message)s')
logger = logging.getLogger("TelemetryDashboard")

# Configuration
HTTP_PORT = 8080
WS_PORT = 8443
ZMQ_PUB_ENDPOINT = "tcp://127.0.0.1:5560" # Where Headless Core pushes telemetry
ZMQ_REP_ENDPOINT = "tcp://127.0.0.1:5561" # Where Headless Core listens for kill switches

# Try to get SECRET from env, fallback for testing
AUTH_SECRET = os.environ.get("VESSEL_SECRET", "quantum_sovereign_133").encode('utf-8')

HTML_CONTENT = """<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Sovereign Multiplexer - 133-Channel Array</title>
    <style>
        :root {
            --bg-color: #0d1117;
            --panel-bg: #161b22;
            --text-primary: #c9d1d9;
            --text-muted: #8b949e;
            --border-color: #30363d;
            --accent-green: #238636;
            --accent-red: #da3633;
            --accent-blue: #58a6ff;
        }
        body {
            background-color: var(--bg-color);
            color: var(--text-primary);
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
            margin: 0;
            padding: 20px;
        }
        h1 { color: var(--accent-blue); font-size: 24px; border-bottom: 1px solid var(--border-color); padding-bottom: 10px; }
        .grid { display: grid; grid-template-columns: 1fr 1fr; gap: 20px; }
        .panel { background-color: var(--panel-bg); border: 1px solid var(--border-color); border-radius: 6px; padding: 15px; }
        .panel-title { font-weight: bold; margin-bottom: 10px; color: var(--text-primary); }
        .metric-row { display: flex; justify-content: space-between; padding: 5px 0; border-bottom: 1px solid var(--border-color); }
        
        .kill-switch-container { margin-top: 20px; padding: 15px; border: 1px solid var(--accent-red); border-radius: 6px; background-color: rgba(218, 54, 51, 0.1); }
        .auth-input { background: var(--bg-color); border: 1px solid var(--border-color); color: white; padding: 8px; width: 200px; border-radius: 4px; }
        .btn-kill { background-color: var(--accent-red); color: white; border: none; padding: 8px 16px; border-radius: 4px; font-weight: bold; cursor: pointer; transition: 0.2s; }
        .btn-kill:hover { background-color: #b62324; }
        
        .progress-container { width: 100%; background-color: var(--bg-color); border: 1px solid var(--border-color); border-radius: 4px; overflow: hidden; height: 12px; margin-top: 5px;}
        .progress-bar { height: 100%; background-color: var(--accent-green); width: 0%; transition: width 0.1s linear; }
        .progress-bar.danger { background-color: var(--accent-red); }
        
        #channels-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(200px, 1fr)); gap: 10px; margin-top: 15px; }
        .channel-card { font-size: 12px; background: var(--bg-color); border: 1px solid var(--border-color); padding: 8px; border-radius: 4px; }
        
        #status-indicator { display: inline-block; width: 10px; height: 10px; border-radius: 50%; background-color: var(--accent-red); margin-left: 10px; }
        .connected { background-color: var(--accent-green) !important; }
    </style>
</head>
<body>
    <h1>Sovereign Quantum Multiplexer <span id="status-indicator"></span></h1>
    
    <div class="grid">
        <div class="panel">
            <div class="panel-title">Global Risk Envelopes (DynamicFlux)</div>
            <div class="metric-row"><span>Total Active Channels</span><span id="active-channels">0 / 133</span></div>
            <div class="metric-row"><span>Aggregate Fidelity</span><span id="agg-fid">0.0000</span></div>
            <div class="metric-row"><span>Systemic Risk G(t)</span><span id="sys-risk">0.00</span></div>
            <div class="metric-row"><span>F-Stop Limit</span><span id="f-stop">0.00</span></div>
        </div>
        
        <div class="panel kill-switch-container">
            <div class="panel-title" style="color: var(--accent-red);">EMERGENCY HALT (KILL SWITCH)</div>
            <p style="font-size: 13px; color: var(--text-muted);">Initiates Phase Zero Decoupling. Flushes ZMQ buffers and collapses Ray Actors instantly.</p>
            <div style="display: flex; gap: 10px; align-items: center;">
                <input type="password" id="auth-secret" class="auth-input" placeholder="Enter Authentication Secret">
                <button class="btn-kill" onclick="triggerHalt()">HALT ALL EXECUTIONS</button>
            </div>
            <div id="halt-response" style="margin-top: 10px; font-weight: bold; font-size: 12px;"></div>
        </div>
    </div>
    
    <div class="panel" style="margin-top: 20px;">
        <div class="panel-title">133-Channel Waveform Telemetry</div>
        <div id="channels-grid"></div>
    </div>

    <script>
        const wsProtocol = window.location.protocol === 'https:' ? 'wss:' : 'ws:';
        let wsLocal;
        
        function initWebSocket() {
            // Force connection to WS port
            wsLocal = new WebSocket(`ws://${window.location.hostname}:8443`);
            const statusInd = document.getElementById('status-indicator');
            
            wsLocal.onopen = () => { statusInd.classList.add('connected'); console.log("WebSocket linked to Antigravity Telemetry"); };
            wsLocal.onclose = () => { statusInd.classList.remove('connected'); setTimeout(initWebSocket, 2000); };
            
            wsLocal.onmessage = (event) => {
                const data = JSON.parse(event.data);
                if (data.type === 'telemetry') {
                    updateTelemetry(data.payload);
                } else if (data.type === 'halt_response') {
                    const respDiv = document.getElementById('halt-response');
                    respDiv.innerText = `RESPONSE: ${data.status} - ${data.message}`;
                    respDiv.style.color = data.status === 'OK' ? 'var(--accent-green)' : 'var(--accent-red)';
                }
            };
        }
        
        function updateTelemetry(payload) {
            // Render basic aggregate metrics
            document.getElementById('sys-risk').innerText = (payload.sys_risk || 0).toFixed(4);
            document.getElementById('f-stop').innerText = (payload.f_stop || 0).toFixed(4);
            
            if (!payload.channels) return;
            
            const cGrid = document.getElementById('channels-grid');
            document.getElementById('active-channels').innerText = `${Object.keys(payload.channels).length} / 133`;
            
            // Re-render or update channels
            for (const [cid, cData] of Object.entries(payload.channels)) {
                let card = document.getElementById(`card-${cid}`);
                if (!card) {
                    card = document.createElement('div');
                    card.id = `card-${cid}`;
                    card.className = 'channel-card';
                    card.innerHTML = `
                        <div style="display:flex; justify-content:space-between"><b>CH_${cid.padStart(3, '0')}</b> <span>F: <span id="f-${cid}">-</span></span></div>
                        <div class="progress-container"><div id="prog-${cid}" class="progress-bar"></div></div>
                        <div style="font-size:10px; margin-top:4px; color:var(--text-muted)">Risk G(t): <span id="rg-${cid}">0.0</span></div>
                    `;
                    cGrid.appendChild(card);
                }
                
                // Update dynamic values
                document.getElementById(`f-${cid}`).innerText = (cData.fid || 0).toFixed(3);
                document.getElementById(`rg-${cid}`).innerText = (cData.risk_g_t || 0).toFixed(2);
                
                // Bar width represents relative risk (0 to 1 limit)
                const riskPercent = Math.min(100, Math.max(0, (cData.risk_g_t || 0) * 100));
                const bar = document.getElementById(`prog-${cid}`);
                bar.style.width = `${riskPercent}%`;
                
                if (cData.halt_danger) {
                    bar.classList.add('danger');
                } else {
                    bar.classList.remove('danger');
                }
            }
        }
        
        // Crypto Logic for Kill Switch HMAC
        async function triggerHalt() {
            const secret = document.getElementById('auth-secret').value;
            if (!secret) {
                alert('Authentication Secret is required for Emergency Halt.');
                return;
            }
            
            // Build payload
            const payload = {
                command: "HALT_ALL",
                timestamp: Date.now(),
                token: "KILL_INIT"
            };
            
            const payloadStr = JSON.stringify(payload);
            
            // Generate HMAC-SHA256 Client-Side to send over secure pipe
            // This prevents plain-text passwords from hitting the backend
            const encoder = new TextEncoder();
            const keyData = encoder.encode(secret);
            const msgData = encoder.encode(payloadStr);
            
            try {
                const cryptoKey = await crypto.subtle.importKey('raw', keyData, { name: 'HMAC', hash: 'SHA-256' }, false, ['sign']);
                const signature = await crypto.subtle.sign('HMAC', cryptoKey, msgData);
                const hashArray = Array.from(new Uint8Array(signature));
                const hashHex = hashArray.map(b => b.toString(16).padStart(2, '0')).join('');
                
                wsLocal.send(JSON.stringify({
                    type: 'kill_request',
                    payload: payload,
                    signature: hashHex
                }));
                
            } catch (e) {
                console.error("Crypto error:", e);
                document.getElementById('halt-response').innerText = `ERROR: Failed to sign request. ${e.message}`;
            }
        }
        
        window.onload = initWebSocket;
    </script>
</body>
</html>
"""

class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, format, *args):
        pass # Suppress standard HTTP logs for performance

def start_http_server():
    """Starts the static HTML dashboard server."""
    # Write the HTML dashboard to a temp index file so SimpleHTTPReq is happy
    html_path = 'dashboard.html'
    if not os.path.exists(html_path):
        with open(html_path, 'w') as f:
            f.write(HTML_CONTENT)
            
    class CustomHandler(QuietHandler):
        def do_GET(self):
            if self.path == '/':
                self.path = '/dashboard.html'
            return super().do_GET()

    httpd = HTTPServer(('127.0.0.1', HTTP_PORT), CustomHandler)
    logger.info(f"Local Read-Only Dashboard hosted at http://127.0.0.1:{HTTP_PORT}")
    httpd.serve_forever()

async def ws_handler(websocket):
    """Handles WebSocket connections from the Dashboard UI"""
    client_ip = websocket.remote_address[0]
    logger.info(f"WebSocket client connected from {client_ip}")

    # Initialize ZMQ Async context
    ctx = zmq.asyncio.Context.instance()
    
    # 1. Telemetry Subscriber (from backend)
    sub = ctx.socket(zmq.SUB)
    sub.connect(ZMQ_PUB_ENDPOINT)
    sub.setsockopt_string(zmq.SUBSCRIBE, "")
    
    # 2. Kill Switch Requester (to backend)
    req = ctx.socket(zmq.REQ)
    req.connect(ZMQ_REP_ENDPOINT)
    req.setsockopt(zmq.RCVTIMEO, 2000) # 2 second timeout for kill confirmation

    # Read ZMQ Telemetry and pipe it into WebSockets
    async def telemetry_forwarder():
        try:
            while True:
                # Wait for ZMQ payload
                msg = await sub.recv_json()
                
                # Forward to browser
                await websocket.send(json.dumps({
                    "type": "telemetry",
                    "payload": msg
                }))
        except asyncio.CancelledError:
            pass
        except Exception as e:
            logger.error(f"Telemetry forwarding crashed: {e}")

    forward_task = asyncio.create_task(telemetry_forwarder())

    try:
        # Listen for KILL commands from browser
        async for message in websocket:
            data = json.loads(message)
            
            if data.get('type') == 'kill_request':
                payload = data.get('payload')
                client_sig = data.get('signature')
                
                # We verify the HMAC in the local middleware before ever bothering the backend.
                payload_str = json.dumps(payload, separators=(',', ':'))
                # Recompute HMAC locally
                expected_hmac = hmac.new(AUTH_SECRET, payload_str.encode('utf-8'), hashlib.sha256).hexdigest()
                
                if hmac.compare_digest(expected_hmac, client_sig):
                    logger.warning("VALID KILL SWITCH DETECTED. FORWARDING TO ENGINE.")
                    await req.send_json({
                        "auth_verified": True, 
                        "command": "HALT_ALL",
                        "timestamp": payload.get('timestamp')
                    })
                    
                    try:
                        reply = await req.recv_json()
                        await websocket.send(json.dumps({"type": "halt_response", "status": "OK", "message": "Backend Halted"}))
                    except zmq.error.Again:
                        await websocket.send(json.dumps({"type": "halt_response", "status": "ERROR", "message": "Backend Unreachable/Timeout"}))
                else:
                    logger.error("INVALID HMAC SIGNATURE DETECTED. POTENTIAL BREACH.")
                    await websocket.send(json.dumps({"type": "halt_response", "status": "ERROR", "message": "Cryptographic Signature Rejected Matrix."}))

    except websockets.exceptions.ConnectionClosed:
        logger.info("WebSocket disconnected.")
    finally:
        forward_task.cancel()
        sub.close()
        req.close()

async def main():
    # Start the standard HTTP server in a separate thread so it doesn't block async loop
    threading.Thread(target=start_http_server, daemon=True).start()
    
    # Start the async websocket server
    logger.info(f"WebSocket Telemetry Pipe listening on ws://127.0.0.1:{WS_PORT}")
    async with websockets.serve(ws_handler, "127.0.0.1", WS_PORT):
        await asyncio.Future()  # run forever

if __name__ == "__main__":
    asyncio.run(main())
