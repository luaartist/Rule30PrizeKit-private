#!/usr/bin/env python3
"""
QUANTUM EVOLVED RANDOM FOREST
Pure Python - NO PICKLE FILES

This is a RandomForest converted to pure Python if/else statements.
Every decision is transparent and readable by humans and judges!

Evolution Stats:
- Elite Trees: 22
- Evolution Stages: 1
- Avg Coherence: 0.8059
- Avg Generation: 4.0
"""

import numpy as np


# Elite Tree #0
# Blake Hash: 0e97920b8302c5983d9cb2986c59354a
# Coherence: 0.828966
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_000(x):
    """Elite Tree - Blake: 0e97920b..., Coherence: 0.8290"""
    if x[37] <= 0.000510:
        if x[97] <= -0.000033:
            if x[1] <= -0.000062:
                if x[66] <= -0.000086:
                    return -0.240121
                else:
                    return 0.285594
            else:
                if x[7] <= 0.000218:
                    return -0.232902
                else:
                    return -1.066914
        else:
            if x[101] <= -0.000033:
                if x[124] <= -0.000059:
                    return 0.169759
                else:
                    return -0.519074
            else:
                if x[64] <= 0.000034:
                    return 0.067224
                else:
                    return -0.168014
    else:
        if x[12] <= -0.000004:
            return -0.080000
        else:
            if x[110] <= -0.000299:
                return -0.080000
            else:
                if x[113] <= -0.000002:
                    return 1.349000
                else:
                    return 1.349000


# Elite Tree #1
# Blake Hash: c29eb046cb63e1a8de3d50c5821b4d9d
# Coherence: 0.826648
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_001(x):
    """Elite Tree - Blake: c29eb046..., Coherence: 0.8266"""
    if x[37] <= 0.000512:
        if x[86] <= 0.000039:
            if x[0] <= 0.000040:
                if x[81] <= 0.000039:
                    return 0.057922
                else:
                    return -0.384289
            else:
                if x[22] <= 0.000001:
                    return -0.938690
                else:
                    return -0.345901
        else:
            if x[76] <= 0.000057:
                if x[22] <= 0.000031:
                    return 0.045947
                else:
                    return -0.352429
            else:
                if x[76] <= 0.000087:
                    return 0.262632
                else:
                    return -0.304541
    else:
        if x[110] <= 0.000020:
            if x[78] <= 0.000132:
                if x[87] <= -0.000003:
                    return 1.349000
                else:
                    return 1.349000
            else:
                return -0.080000
        else:
            if x[59] <= -0.000500:
                return -0.080000
            else:
                return -0.080000


# Elite Tree #2
# Blake Hash: 11c6cb1c039f55e61089acd27465c8c5
# Coherence: 0.823160
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_002(x):
    """Elite Tree - Blake: 11c6cb1c..., Coherence: 0.8232"""
    if x[21] <= 0.000030:
        if x[41] <= -0.000041:
            if x[32] <= -0.000056:
                if x[125] <= 0.000020:
                    return 0.130295
                else:
                    return -0.607799
            else:
                if x[9] <= -0.000105:
                    return 0.117927
                else:
                    return -0.441898
        else:
            if x[14] <= -0.000033:
                if x[77] <= -0.000036:
                    return -0.311499
                else:
                    return -0.058409
            else:
                if x[24] <= 0.000133:
                    return 0.062476
                else:
                    return 0.556016
    else:
        if x[72] <= -0.000066:
            if x[21] <= 0.000062:
                if x[36] <= -0.000080:
                    return -0.799000
                else:
                    return -1.505273
            else:
                if x[36] <= -0.000398:
                    return -0.080000
                else:
                    return -0.799000
        else:
            if x[21] <= 0.000060:
                if x[111] <= 0.000035:
                    return -0.094988
                else:
                    return -0.328147
            else:
                if x[76] <= 0.000080:
                    return 0.250804
                else:
                    return -0.207445


# Elite Tree #3
# Blake Hash: bf2c401f42bb77b7068026eb30bfde19
# Coherence: 0.819603
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_003(x):
    """Elite Tree - Blake: bf2c401f..., Coherence: 0.8196"""
    if x[37] <= 0.000502:
        if x[43] <= 0.000084:
            if x[63] <= -0.000039:
                if x[123] <= -0.000058:
                    return 0.130486
                else:
                    return -0.374114
            else:
                if x[48] <= -0.000317:
                    return 0.671371
                else:
                    return 0.042549
        else:
            if x[42] <= 0.000041:
                if x[1] <= -0.000010:
                    return -1.498000
                else:
                    return -0.830959
            else:
                if x[71] <= 0.000159:
                    return -0.278279
                else:
                    return 0.020270
    else:
        if x[120] <= 0.000021:
            if x[96] <= 0.000132:
                if x[45] <= 0.000258:
                    return 1.349000
                else:
                    return -0.080000
            else:
                return -0.080000
        else:
            if x[21] <= -0.000285:
                return -0.080000
            else:
                return -0.080000


# Elite Tree #4
# Blake Hash: 87da7902deee78ddc48f909bd11d5835
# Coherence: 0.812628
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_004(x):
    """Elite Tree - Blake: 87da7902..., Coherence: 0.8126"""
    if x[31] <= -0.000607:
        if x[98] <= -0.000236:
            return -0.080000
        else:
            if x[81] <= -0.000001:
                return 1.349000
            else:
                if x[43] <= -0.000254:
                    return 1.349000
                else:
                    return 1.349000
    else:
        if x[4] <= 0.000036:
            if x[43] <= 0.000080:
                if x[99] <= -0.000041:
                    return -0.197746
                else:
                    return 0.068269
            else:
                if x[115] <= 0.000002:
                    return -0.493919
                else:
                    return -1.179576
        else:
            if x[97] <= 0.000060:
                if x[59] <= 0.000014:
                    return 0.148870
                else:
                    return -0.301853
            else:
                if x[124] <= 0.000002:
                    return -0.577952
                else:
                    return 0.136876


# Elite Tree #5
# Blake Hash: 7f11eac57f95759575287686899d808e
# Coherence: 0.811937
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_005(x):
    """Elite Tree - Blake: 7f11eac5..., Coherence: 0.8119"""
    if x[81] <= 0.000044:
        if x[36] <= -0.000041:
            if x[72] <= -0.000060:
                if x[121] <= -0.000050:
                    return 0.229820
                else:
                    return -0.340123
            else:
                if x[59] <= -0.000026:
                    return -0.339899
                else:
                    return 0.274749
        else:
            if x[7] <= 0.000034:
                if x[101] <= -0.000034:
                    return -0.230631
                else:
                    return 0.080768
            else:
                if x[96] <= -0.000017:
                    return -0.769172
                else:
                    return -0.158861
    else:
        if x[124] <= 0.000060:
            if x[127] <= -0.000031:
                if x[1] <= -0.000025:
                    return -0.011583
                else:
                    return 0.501492
            else:
                if x[9] <= -0.000024:
                    return -0.112224
                else:
                    return -0.500679
        else:
            if x[114] <= 0.000002:
                if x[8] <= -0.000006:
                    return 0.079467
                else:
                    return 0.563455
            else:
                if x[42] <= 0.000058:
                    return -0.280724
                else:
                    return 0.177902


# Elite Tree #6
# Blake Hash: 03bbf419e6e64f0dd1521a2ec0f55e51
# Coherence: 0.811324
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_006(x):
    """Elite Tree - Blake: 03bbf419..., Coherence: 0.8113"""
    if x[105] <= -0.000038:
        if x[25] <= -0.000062:
            if x[88] <= -0.000078:
                if x[47] <= 0.000011:
                    return -0.351337
                else:
                    return 0.137180
            else:
                if x[46] <= -0.000070:
                    return 0.748191
                else:
                    return 0.082037
        else:
            if x[7] <= 0.000056:
                if x[75] <= -0.000065:
                    return 0.143155
                else:
                    return -0.382608
            else:
                if x[40] <= 0.000052:
                    return -1.160710
                else:
                    return -0.705839
    else:
        if x[90] <= 0.000031:
            if x[113] <= -0.000050:
                if x[67] <= 0.000045:
                    return -0.305572
                else:
                    return -0.981784
            else:
                if x[43] <= 0.000083:
                    return 0.075954
                else:
                    return -0.589469
        else:
            if x[53] <= 0.000060:
                if x[127] <= 0.000063:
                    return -0.334444
                else:
                    return 0.110658
            else:
                if x[20] <= 0.000077:
                    return 0.386672
                else:
                    return -0.245843


# Elite Tree #7
# Blake Hash: 42aa9a702dcf6030bd686b6e702040a8
# Coherence: 0.810449
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_007(x):
    """Elite Tree - Blake: 42aa9a70..., Coherence: 0.8104"""
    if x[37] <= -0.000553:
        if x[85] <= -0.000064:
            return -0.080000
        else:
            if x[59] <= -0.000002:
                return 1.349000
            else:
                if x[102] <= -0.000001:
                    return 1.349000
                else:
                    return 1.349000
    else:
        if x[70] <= -0.000038:
            if x[123] <= -0.000053:
                if x[63] <= -0.000076:
                    return -0.151356
                else:
                    return 0.155211
            else:
                if x[112] <= -0.000016:
                    return -0.494055
                else:
                    return -0.003519
        else:
            if x[15] <= 0.000040:
                if x[67] <= 0.000038:
                    return 0.050405
                else:
                    return -0.353837
            else:
                if x[59] <= 0.000059:
                    return -0.345808
                else:
                    return 0.046540


# Elite Tree #8
# Blake Hash: 68790ca3a453fbe97573c684e8421241
# Coherence: 0.810226
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_008(x):
    """Elite Tree - Blake: 68790ca3..., Coherence: 0.8102"""
    if x[31] <= -0.000581:
        if x[81] <= -0.000029:
            return -0.080000
        else:
            if x[44] <= -0.000002:
                return 1.349000
            else:
                if x[16] <= -0.000068:
                    return 1.349000
                else:
                    return 1.349000
    else:
        if x[7] <= 0.000044:
            if x[81] <= -0.000036:
                if x[119] <= -0.000058:
                    return 0.118935
                else:
                    return -0.354388
            else:
                if x[43] <= 0.000086:
                    return 0.065904
                else:
                    return -0.597086
        else:
            if x[113] <= -0.000031:
                if x[101] <= -0.000210:
                    return -0.187850
                else:
                    return -1.005509
            else:
                if x[72] <= -0.000032:
                    return -1.121328
                else:
                    return -0.132252


# Elite Tree #9
# Blake Hash: e2f6d59881a08adda5a6b5ccb486e74c
# Coherence: 0.807791
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_009(x):
    """Elite Tree - Blake: e2f6d598..., Coherence: 0.8078"""
    if x[43] <= 0.000046:
        if x[113] <= -0.000035:
            if x[121] <= -0.000055:
                if x[24] <= -0.000090:
                    return -0.255607
                else:
                    return 0.235029
            else:
                if x[89] <= -0.000051:
                    return -0.514993
                else:
                    return -0.286846
        else:
            if x[4] <= -0.000037:
                if x[45] <= -0.000018:
                    return -0.426779
                else:
                    return 0.404833
            else:
                if x[63] <= 0.000038:
                    return 0.064867
                else:
                    return -0.280181
    else:
        if x[22] <= -0.000001:
            if x[37] <= 0.000006:
                if x[39] <= -0.000092:
                    return -0.080000
                else:
                    return -1.246000
            else:
                return 0.312700
        else:
            if x[127] <= 0.000062:
                if x[66] <= -0.000001:
                    return 0.102922
                else:
                    return -0.406536
            else:
                if x[38] <= 0.000016:
                    return 1.349000
                else:
                    return 0.079694


# Elite Tree #10
# Blake Hash: 593930539b987ae186ca26b6afb993f3
# Coherence: 0.805417
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_010(x):
    """Elite Tree - Blake: 59393053..., Coherence: 0.8054"""
    if x[87] <= 0.000298:
        if x[126] <= 0.000040:
            if x[60] <= -0.000036:
                if x[99] <= -0.000060:
                    return 0.008418
                else:
                    return -0.359567
            else:
                if x[22] <= 0.000034:
                    return 0.063600
                else:
                    return -0.261222
        else:
            if x[53] <= 0.000060:
                if x[58] <= 0.000010:
                    return -0.051937
                else:
                    return -0.348170
            else:
                if x[88] <= 0.000084:
                    return 0.467233
                else:
                    return -0.150291
    else:
        if x[121] <= 0.000005:
            if x[4] <= -0.000056:
                return 0.546000
            else:
                if x[87] <= 0.000303:
                    return -1.125000
                else:
                    return -1.498000
        else:
            if x[39] <= 0.000166:
                if x[112] <= 0.000029:
                    return -0.007500
                else:
                    return -1.498000
            else:
                return 0.546000


# Elite Tree #11
# Blake Hash: bdf138b0c400b48833fe338e915becd3
# Coherence: 0.804099
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_011(x):
    """Elite Tree - Blake: bdf138b0..., Coherence: 0.8041"""
    if x[75] <= -0.000032:
        if x[123] <= -0.000060:
            if x[46] <= -0.000088:
                if x[101] <= -0.000119:
                    return 0.033038
                else:
                    return -0.290559
            else:
                if x[21] <= -0.000065:
                    return 0.451815
                else:
                    return 0.075546
        else:
            if x[114] <= -0.000034:
                if x[9] <= 0.000052:
                    return -0.446344
                else:
                    return 0.586000
            else:
                if x[73] <= -0.000024:
                    return -0.080001
                else:
                    return -0.365202
    else:
        if x[70] <= 0.000034:
            if x[31] <= -0.000259:
                if x[96] <= 0.000002:
                    return 1.349000
                else:
                    return 0.457545
            else:
                if x[48] <= -0.000274:
                    return 0.655940
                else:
                    return 0.055938
        else:
            if x[93] <= 0.000060:
                if x[112] <= 0.000022:
                    return -0.052570
                else:
                    return -0.371520
            else:
                if x[104] <= 0.000080:
                    return 0.252168
                else:
                    return -0.369917


# Elite Tree #12
# Blake Hash: 5a2983606b50a343bc152f401c0cff04
# Coherence: 0.803009
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_012(x):
    """Elite Tree - Blake: 5a298360..., Coherence: 0.8030"""
    if x[37] <= 0.000510:
        if x[38] <= 0.000031:
            if x[21] <= -0.000036:
                if x[67] <= -0.000055:
                    return 0.081495
                else:
                    return -0.308882
            else:
                if x[24] <= 0.000145:
                    return 0.047313
                else:
                    return 0.549979
        else:
            if x[44] <= 0.000061:
                if x[27] <= 0.000023:
                    return -0.686009
                else:
                    return -0.222047
            else:
                if x[98] <= 0.000083:
                    return 0.317129
                else:
                    return -0.273685
    else:
        if x[110] <= 0.000020:
            if x[82] <= 0.000023:
                if x[12] <= -0.000001:
                    return 1.349000
                else:
                    return 1.349000
            else:
                return -0.080000
        else:
            if x[77] <= -0.000604:
                return -0.080000
            else:
                return -0.080000


# Elite Tree #13
# Blake Hash: 072280367b6d9c69ad775b00ec1cbf4b
# Coherence: 0.801937
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_013(x):
    """Elite Tree - Blake: 07228036..., Coherence: 0.8019"""
    if x[95] <= -0.000034:
        if x[59] <= -0.000054:
            if x[67] <= 0.000031:
                if x[55] <= -0.000080:
                    return -0.343714
                else:
                    return 0.200202
            else:
                if x[21] <= 0.000062:
                    return -1.498000
                else:
                    return -0.080000
        else:
            if x[14] <= -0.000066:
                if x[53] <= -0.000085:
                    return -0.204720
                else:
                    return 0.273453
            else:
                if x[63] <= -0.000042:
                    return -0.505438
                else:
                    return -0.239258
    else:
        if x[11] <= 0.000037:
            if x[7] <= -0.000059:
                if x[115] <= 0.000015:
                    return -0.158281
                else:
                    return -0.890877
            else:
                if x[101] <= -0.000032:
                    return -0.264195
                else:
                    return 0.075045
        else:
            if x[109] <= 0.000060:
                if x[101] <= 0.000033:
                    return 0.135882
                else:
                    return -0.441726
            else:
                if x[73] <= 0.000086:
                    return 0.300923
                else:
                    return -0.240726


# Elite Tree #14
# Blake Hash: b9e34076230b0b4e813eb45076ba2da7
# Coherence: 0.801461
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_014(x):
    """Elite Tree - Blake: b9e34076..., Coherence: 0.8015"""
    if x[45] <= -0.000034:
        if x[124] <= -0.000061:
            if x[13] <= -0.000081:
                if x[95] <= -0.000118:
                    return 0.062651
                else:
                    return -0.302746
            else:
                if x[76] <= -0.000061:
                    return 0.767063
                else:
                    return -0.013964
        else:
            if x[97] <= -0.000001:
                if x[58] <= -0.000039:
                    return -0.407048
                else:
                    return -0.167807
            else:
                if x[65] <= 0.000013:
                    return 0.064146
                else:
                    return 0.414190
    else:
        if x[35] <= 0.000038:
            if x[127] <= -0.000154:
                if x[6] <= -0.000001:
                    return 0.450726
                else:
                    return 1.190928
            else:
                if x[66] <= 0.000039:
                    return 0.055834
                else:
                    return -0.200745
        else:
            if x[124] <= 0.000056:
                if x[60] <= 0.000027:
                    return 0.091185
                else:
                    return -0.392369
            else:
                if x[8] <= 0.000057:
                    return -0.176692
                else:
                    return 0.225283


# Elite Tree #15
# Blake Hash: 845225c2e6698cd4007ae21637f84a2a
# Coherence: 0.799900
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_015(x):
    """Elite Tree - Blake: 845225c2..., Coherence: 0.7999"""
    if x[7] <= 0.000040:
        if x[108] <= -0.000034:
            if x[123] <= -0.000061:
                if x[70] <= -0.000078:
                    return -0.096280
                else:
                    return 0.326112
            else:
                if x[114] <= -0.000012:
                    return -0.339722
                else:
                    return 0.061413
        else:
            if x[112] <= 0.000149:
                if x[101] <= 0.000034:
                    return 0.077255
                else:
                    return -0.250746
            else:
                if x[111] <= 0.000034:
                    return -0.517711
                else:
                    return -0.971534
    else:
        if x[124] <= 0.000065:
            if x[65] <= -0.000016:
                if x[121] <= -0.000048:
                    return 0.177800
                else:
                    return -0.752176
            else:
                if x[72] <= -0.000025:
                    return -1.249621
                else:
                    return -0.204614
        else:
            if x[28] <= 0.000080:
                if x[123] <= 0.000066:
                    return -0.151545
                else:
                    return 0.828519
            else:
                if x[48] <= 0.000115:
                    return -0.241995
                else:
                    return 0.390981


# Elite Tree #16
# Blake Hash: 1b0bc5d1472ae377339f961397dc218c
# Coherence: 0.795622
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_016(x):
    """Elite Tree - Blake: 1b0bc5d1..., Coherence: 0.7956"""
    if x[11] <= 0.000037:
        if x[98] <= -0.000030:
            if x[44] <= -0.000062:
                if x[28] <= -0.000086:
                    return -0.315697
                else:
                    return 0.317010
            else:
                if x[88] <= -0.000033:
                    return -0.344845
                else:
                    return -0.017394
        else:
            if x[75] <= -0.000032:
                if x[39] <= -0.000021:
                    return -0.269723
                else:
                    return 0.150631
            else:
                if x[76] <= 0.000031:
                    return 0.061879
                else:
                    return -0.254381
    else:
        if x[53] <= 0.000059:
            if x[85] <= 0.000031:
                if x[14] <= 0.000031:
                    return -0.292944
                else:
                    return 0.154550
            else:
                if x[9] <= 0.000069:
                    return -0.394108
                else:
                    return -0.032076
        else:
            if x[36] <= 0.000082:
                if x[109] <= 0.000055:
                    return -0.284147
                else:
                    return 0.388522
            else:
                if x[43] <= 0.000084:
                    return 0.087400
                else:
                    return -0.380212


# Elite Tree #17
# Blake Hash: b3457dc5ee86563b0fde2238055b1325
# Coherence: 0.795072
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_017(x):
    """Elite Tree - Blake: b3457dc5..., Coherence: 0.7951"""
    if x[113] <= 0.000040:
        if x[37] <= 0.000376:
            if x[43] <= 0.000079:
                if x[7] <= 0.000043:
                    return 0.059400
                else:
                    return -0.209747
            else:
                if x[33] <= 0.000125:
                    return -0.804469
                else:
                    return -0.062111
        else:
            if x[109] <= -0.000107:
                return -0.080000
            else:
                if x[48] <= -0.000487:
                    return 1.349000
                else:
                    return 1.349000
    else:
        if x[48] <= 0.000052:
            if x[61] <= -0.000001:
                if x[88] <= 0.000001:
                    return -0.330546
                else:
                    return 0.291737
            else:
                if x[55] <= 0.000663:
                    return -0.403572
                else:
                    return 0.912529
        else:
            if x[71] <= 0.000054:
                if x[43] <= 0.000055:
                    return -0.356950
                else:
                    return -0.011723
            else:
                if x[121] <= 0.000060:
                    return -0.124615
                else:
                    return 0.250169


# Elite Tree #18
# Blake Hash: d7a35db32971f8c539a27f95d6f17c6b
# Coherence: 0.794469
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_018(x):
    """Elite Tree - Blake: d7a35db3..., Coherence: 0.7945"""
    if x[88] <= -0.000033:
        if x[122] <= -0.000061:
            if x[88] <= -0.000080:
                if x[99] <= -0.000114:
                    return 0.083010
                else:
                    return -0.214810
            else:
                if x[64] <= -0.000054:
                    return 0.492695
                else:
                    return -0.498841
        else:
            if x[85] <= -0.000047:
                if x[112] <= -0.000015:
                    return -0.492740
                else:
                    return 0.033589
            else:
                if x[9] <= 0.000024:
                    return -0.251947
                else:
                    return 0.285688
    else:
        if x[48] <= -0.000272:
            if x[28] <= 0.000030:
                if x[81] <= -0.000001:
                    return 0.112215
                else:
                    return 1.013073
            else:
                if x[126] <= 0.000035:
                    return -0.667300
                else:
                    return 0.298583
        else:
            if x[31] <= -0.000262:
                if x[104] <= 0.000002:
                    return 1.349000
                else:
                    return 0.577000
            else:
                if x[7] <= -0.000060:
                    return -0.250824
                else:
                    return 0.043762


# Elite Tree #19
# Blake Hash: a5c811bd6900bc9e7f4d5e3eacfe86a7
# Coherence: 0.790487
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_019(x):
    """Elite Tree - Blake: a5c811bd..., Coherence: 0.7905"""
    if x[81] <= -0.000042:
        if x[124] <= -0.000061:
            if x[13] <= -0.000091:
                if x[59] <= -0.000119:
                    return -0.005526
                else:
                    return -0.521236
            else:
                if x[60] <= -0.000055:
                    return 0.521011
                else:
                    return 0.023551
        else:
            if x[75] <= -0.000007:
                if x[100] <= -0.000002:
                    return -0.378088
                else:
                    return 0.141089
            else:
                if x[127] <= -0.000013:
                    return 0.451580
                else:
                    return -0.782655
    else:
        if x[87] <= -0.000294:
            if x[125] <= -0.000027:
                return 0.355000
            else:
                if x[5] <= -0.000002:
                    return -1.498000
                else:
                    return -1.317516
        else:
            if x[112] <= 0.000161:
                if x[77] <= 0.000028:
                    return 0.078390
                else:
                    return -0.150591
            else:
                if x[0] <= 0.000182:
                    return -0.543494
                else:
                    return 0.141708


# Elite Tree #20
# Blake Hash: 547ec7bd54b1b6bf9b3137c207af2978
# Coherence: 0.788982
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_020(x):
    """Elite Tree - Blake: 547ec7bd..., Coherence: 0.7890"""
    if x[101] <= 0.000039:
        if x[113] <= 0.000054:
            if x[28] <= -0.000039:
                if x[109] <= -0.000057:
                    return 0.114489
                else:
                    return -0.388799
            else:
                if x[81] <= -0.000040:
                    return -0.423136
                else:
                    return 0.080439
        else:
            if x[27] <= 0.000025:
                if x[102] <= -0.000001:
                    return -0.312351
                else:
                    return -0.682040
            else:
                if x[58] <= 0.000054:
                    return -0.296891
                else:
                    return 0.212475
    else:
        if x[76] <= 0.000057:
            if x[98] <= 0.000059:
                if x[28] <= 0.000032:
                    return -0.090847
                else:
                    return -0.474141
            else:
                if x[36] <= 0.000068:
                    return -0.229093
                else:
                    return 0.523969
        else:
            if x[101] <= 0.000091:
                if x[109] <= 0.000066:
                    return 0.017337
                else:
                    return 0.628801
            else:
                if x[33] <= 0.000124:
                    return -0.456121
                else:
                    return 0.034470


# Elite Tree #21
# Blake Hash: f79431d1200838bf50d308eff818b10d
# Coherence: 0.786064
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_021(x):
    """Elite Tree - Blake: f79431d1..., Coherence: 0.7861"""
    if x[7] <= 0.000034:
        if x[6] <= -0.000036:
            if x[45] <= -0.000014:
                if x[21] <= -0.000056:
                    return -0.007626
                else:
                    return -0.337633
            else:
                if x[76] <= 0.000017:
                    return 0.584795
                else:
                    return 0.139571
        else:
            if x[0] <= 0.000036:
                if x[81] <= 0.000040:
                    return 0.083109
                else:
                    return -0.443720
            else:
                if x[15] <= 0.000055:
                    return -0.371663
                else:
                    return 0.516081
    else:
        if x[6] <= -0.000013:
            if x[46] <= 0.000018:
                if x[123] <= -0.000008:
                    return -0.796159
                else:
                    return -1.282342
            else:
                if x[36] <= 0.000001:
                    return -0.057250
                else:
                    return 0.104000
        else:
            if x[113] <= -0.000046:
                if x[68] <= -0.000063:
                    return -0.159250
                else:
                    return -1.028694
            else:
                if x[53] <= 0.000059:
                    return -0.189489
                else:
                    return 0.121088


def predict(eeg_sample):
    """
    Ensemble prediction from 22 evolved elite trees
    
    Args:
        eeg_sample: EEG data (features used for training)
    Returns:
        Prediction (float)
    """
    predictions = [
        elite_tree_000(eeg_sample),
        elite_tree_001(eeg_sample),
        elite_tree_002(eeg_sample),
        elite_tree_003(eeg_sample),
        elite_tree_004(eeg_sample),
        elite_tree_005(eeg_sample),
        elite_tree_006(eeg_sample),
        elite_tree_007(eeg_sample),
        elite_tree_008(eeg_sample),
        elite_tree_009(eeg_sample),
        elite_tree_010(eeg_sample),
        elite_tree_011(eeg_sample),
        elite_tree_012(eeg_sample),
        elite_tree_013(eeg_sample),
        elite_tree_014(eeg_sample),
        elite_tree_015(eeg_sample),
        elite_tree_016(eeg_sample),
        elite_tree_017(eeg_sample),
        elite_tree_018(eeg_sample),
        elite_tree_019(eeg_sample),
        elite_tree_020(eeg_sample),
        elite_tree_021(eeg_sample),
    ]
    return np.mean(predictions)


class EvolvedQuantumForest:
    """Wrapper class for sklearn-like API"""
    
    def predict(self, X):
        """Predict on multiple samples"""
        if X.ndim == 1:
            return predict(X)
        else:
            return np.array([predict(x) for x in X])
