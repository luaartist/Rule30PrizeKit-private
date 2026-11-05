#!/usr/bin/env python3
"""
QUANTUM EVOLVED RANDOM FOREST
Pure Python - NO PICKLE FILES

This is a RandomForest converted to pure Python if/else statements.
Every decision is transparent and readable by humans and judges!

Evolution Stats:
- Elite Trees: 22
- Evolution Stages: 1
- Avg Coherence: 0.9127
- Avg Generation: 4.0
"""

import numpy as np


# Elite Tree #0
# Blake Hash: 17b5ea29053c5ed80fe279e207f8146b
# Coherence: 0.937584
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_000(x):
    """Elite Tree - Blake: 17b5ea29..., Coherence: 0.9376"""
    if x[43] <= 0.000171:
        if x[106] <= -0.016862:
            if x[118] <= -0.001655:
                return 1.298491
            else:
                return 1.933980
        else:
            if x[18] <= 0.000257:
                return 1.541758
            else:
                return 1.285000
    else:
        if x[104] <= 0.000055:
            if x[47] <= -0.001843:
                return 1.013596
            else:
                return 1.669175
        else:
            if x[43] <= 0.000588:
                return 1.408261
            else:
                return 1.565638


# Elite Tree #1
# Blake Hash: b6f8b4d7f2d2e63175309654138d7617
# Coherence: 0.935156
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_001(x):
    """Elite Tree - Blake: b6f8b4d7..., Coherence: 0.9352"""
    if x[66] <= -0.000247:
        if x[73] <= 0.000063:
            if x[96] <= -0.000159:
                return 1.487507
            else:
                return 1.637923
        else:
            if x[47] <= 0.000078:
                return 1.222374
            else:
                return 1.690326
    else:
        if x[66] <= 0.000276:
            if x[47] <= 0.001015:
                return 1.538578
            else:
                return 1.410984
        else:
            if x[56] <= 0.000718:
                return 1.626869
            else:
                return 1.467015


# Elite Tree #2
# Blake Hash: a0e1a05f3e1efe86dce937c9b8b7f40f
# Coherence: 0.931412
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_002(x):
    """Elite Tree - Blake: a0e1a05f..., Coherence: 0.9314"""
    if x[40] <= -0.000194:
        if x[106] <= -0.000198:
            if x[57] <= -0.000189:
                return 1.488522
            else:
                return 1.977909
        else:
            if x[10] <= 0.000109:
                return 1.697417
            else:
                return 1.967140
    else:
        if x[44] <= -0.000170:
            if x[65] <= -0.000045:
                return 1.159095
            else:
                return 1.568525
        else:
            if x[56] <= -0.000342:
                return 1.860683
            else:
                return 1.543318


# Elite Tree #3
# Blake Hash: b111e08710d8174c3331cdfb707493ea
# Coherence: 0.928883
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_003(x):
    """Elite Tree - Blake: b111e087..., Coherence: 0.9289"""
    if x[106] <= -0.016825:
        if x[69] <= -0.000033:
            if x[108] <= -0.000013:
                return 1.664062
            else:
                return 0.187500
        else:
            if x[81] <= 0.000087:
                return 1.940065
            else:
                return 0.852941
    else:
        if x[122] <= 0.000111:
            if x[66] <= 0.000187:
                return 1.539999
            else:
                return 1.625417
        else:
            if x[48] <= -0.000608:
                return 1.082700
            else:
                return 1.489060


# Elite Tree #4
# Blake Hash: 946e29046934efcf4467f0ee07850c48
# Coherence: 0.926906
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_004(x):
    """Elite Tree - Blake: 946e2904..., Coherence: 0.9269"""
    if x[66] <= -0.000244:
        if x[72] <= -0.000134:
            if x[120] <= -0.006010:
                return 0.112714
            else:
                return 1.546488
        else:
            if x[20] <= -0.000053:
                return 1.775580
            else:
                return 1.629740
    else:
        if x[48] <= 0.005292:
            if x[51] <= -0.000252:
                return 1.718862
            else:
                return 1.540618
        else:
            if x[94] <= 0.000046:
                return 1.242468
            else:
                return 1.578511


# Elite Tree #5
# Blake Hash: d59ccc9c4b122cab7c2430b363a25970
# Coherence: 0.924172
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_005(x):
    """Elite Tree - Blake: d59ccc9c..., Coherence: 0.9242"""
    if x[0] <= 0.002707:
        if x[105] <= 0.000082:
            if x[114] <= 0.000581:
                return 1.544163
            else:
                return 2.020527
        else:
            if x[73] <= -0.000158:
                return 0.748336
            else:
                return 1.451195
    else:
        if x[79] <= 0.002806:
            if x[85] <= -0.000013:
                return 0.396034
            else:
                return 1.104192
        else:
            if x[17] <= 0.015228:
                return 1.502399
            else:
                return 1.849617


# Elite Tree #6
# Blake Hash: 1803521ac214a7f7ed765c1f998ed730
# Coherence: 0.924080
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_006(x):
    """Elite Tree - Blake: 1803521a..., Coherence: 0.9241"""
    if x[118] <= 0.001158:
        if x[67] <= 0.001250:
            if x[59] <= -0.000122:
                return 1.462178
            else:
                return 1.545978
        else:
            if x[59] <= 0.000077:
                return 1.997587
            else:
                return 1.587228
    else:
        if x[109] <= -0.000030:
            if x[47] <= -0.000060:
                return 1.456133
            else:
                return 1.730236
        else:
            if x[66] <= 0.015957:
                return 1.483550
            else:
                return 1.960954


# Elite Tree #7
# Blake Hash: ba022e6c80ab7d3a8c2339347e47abc4
# Coherence: 0.915359
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_007(x):
    """Elite Tree - Blake: ba022e6c..., Coherence: 0.9154"""
    if x[52] <= -0.000160:
        if x[124] <= -0.000171:
            if x[118] <= 0.003017:
                return 1.551982
            else:
                return 0.526891
        else:
            if x[31] <= 0.000111:
                return 1.759057
            else:
                return 2.029573
    else:
        if x[96] <= -0.000125:
            if x[123] <= 0.000154:
                return 1.354272
            else:
                return 0.912211
        else:
            if x[73] <= -0.000371:
                return 1.736447
            else:
                return 1.542440


# Elite Tree #8
# Blake Hash: 871aaab903e88faf2a18b165741f7015
# Coherence: 0.914743
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_008(x):
    """Elite Tree - Blake: 871aaab9..., Coherence: 0.9147"""
    if x[120] <= 0.015322:
        if x[46] <= -0.000297:
            if x[123] <= -0.000166:
                return 1.568439
            else:
                return 1.906731
        else:
            if x[99] <= -0.000155:
                return 1.399655
            else:
                return 1.542348
    else:
        if x[87] <= -0.000229:
            if x[5] <= 0.000001:
                return 1.556469
            else:
                return 1.029436
        else:
            if x[78] <= 0.000019:
                return 1.791278
            else:
                return 2.261458


# Elite Tree #9
# Blake Hash: dd29509f6f6ccf4162913d47d03a4af3
# Coherence: 0.913812
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_009(x):
    """Elite Tree - Blake: dd29509f..., Coherence: 0.9138"""
    if x[104] <= 0.000093:
        if x[126] <= 0.000584:
            if x[7] <= -0.003536:
                return 1.647582
            else:
                return 1.540752
        else:
            if x[78] <= -0.000045:
                return 1.196398
            else:
                return 1.706151
    else:
        if x[127] <= -0.000114:
            if x[97] <= -0.000169:
                return 0.236607
            else:
                return 1.302532
        else:
            if x[43] <= 0.000589:
                return 1.429213
            else:
                return 1.568131


# Elite Tree #10
# Blake Hash: e64cdcb0af4c26b13acd5b23e8db7844
# Coherence: 0.908822
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_010(x):
    """Elite Tree - Blake: e64cdcb0..., Coherence: 0.9088"""
    if x[126] <= -0.000395:
        if x[34] <= -0.000044:
            if x[50] <= 0.000008:
                return 1.586581
            else:
                return 1.185881
        else:
            if x[20] <= -0.000803:
                return 0.166667
            else:
                return 1.701770
    else:
        if x[62] <= -0.001419:
            if x[106] <= 0.000000:
                return 1.852769
            else:
                return 1.498627
        else:
            if x[79] <= -0.000067:
                return 1.441113
            else:
                return 1.541444


# Elite Tree #11
# Blake Hash: a01c686f917c7c68404e6b3d79488394
# Coherence: 0.907617
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_011(x):
    """Elite Tree - Blake: a01c686f..., Coherence: 0.9076"""
    if x[106] <= -0.016849:
        if x[29] <= 0.000005:
            if x[120] <= 0.000028:
                return 1.889330
            else:
                return 1.259639
        else:
            if x[65] <= -0.000058:
                return 0.187500
            else:
                return 1.977135
    else:
        if x[66] <= -0.000232:
            if x[118] <= 0.207078:
                return 1.626415
            else:
                return 0.500000
        else:
            if x[48] <= 0.006776:
                return 1.540189
            else:
                return 1.287985


# Elite Tree #12
# Blake Hash: 751fae7fddf3393ad996385ea1cd4ef5
# Coherence: 0.907392
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_012(x):
    """Elite Tree - Blake: 751fae7f..., Coherence: 0.9074"""
    if x[125] <= 0.100221:
        if x[7] <= -0.005266:
            if x[28] <= 0.000107:
                return 1.621915
            else:
                return 1.810989
        else:
            if x[10] <= 0.002497:
                return 1.542147
            else:
                return 1.821255
    else:
        if x[13] <= -0.000019:
            if x[8] <= -0.000008:
                return 1.856851
            else:
                return 2.432654
        else:
            if x[53] <= 0.000006:
                return 1.689788
            else:
                return 1.973022


# Elite Tree #13
# Blake Hash: a4873633c3b69b9813e4f680d66eca66
# Coherence: 0.904946
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_013(x):
    """Elite Tree - Blake: a4873633..., Coherence: 0.9049"""
    if x[40] <= -0.000196:
        if x[11] <= -0.000575:
            if x[10] <= 0.000101:
                return 1.465085
            else:
                return 1.898842
        else:
            if x[29] <= -0.000443:
                return 1.434216
            else:
                return 1.735017
    else:
        if x[7] <= -0.006361:
            if x[100] <= -0.000070:
                return 1.061012
            else:
                return 1.659897
        else:
            if x[106] <= -0.017191:
                return 1.909002
            else:
                return 1.541169


# Elite Tree #14
# Blake Hash: df85b8587b183fa5b6a2f95a28f4e23c
# Coherence: 0.904376
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_014(x):
    """Elite Tree - Blake: df85b858..., Coherence: 0.9044"""
    if x[95] <= -0.000102:
        if x[19] <= 0.000378:
            if x[31] <= 0.000656:
                return 1.512148
            else:
                return 0.829375
        else:
            if x[24] <= 0.000744:
                return 0.623270
            else:
                return 1.523613
    else:
        if x[82] <= -0.000148:
            if x[66] <= -0.000055:
                return 1.642002
            else:
                return 1.899784
        else:
            if x[66] <= -0.000183:
                return 1.630163
            else:
                return 1.538884


# Elite Tree #15
# Blake Hash: 703f33c58a7095ada7b64b85f5f4b13c
# Coherence: 0.903272
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_015(x):
    """Elite Tree - Blake: 703f33c5..., Coherence: 0.9033"""
    if x[7] <= -0.005285:
        if x[49] <= 0.000112:
            if x[51] <= -0.007365:
                return 1.057965
            else:
                return 1.658628
        else:
            if x[46] <= 0.000190:
                return 1.864099
            else:
                return 2.593750
    else:
        if x[127] <= -0.000240:
            if x[67] <= -0.000139:
                return 1.563653
            else:
                return 1.341060
        else:
            if x[66] <= -0.000231:
                return 1.631500
            else:
                return 1.538741


# Elite Tree #16
# Blake Hash: 32437314e3f2413363d8ef4781e9e2d9
# Coherence: 0.903240
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_016(x):
    """Elite Tree - Blake: 32437314..., Coherence: 0.9032"""
    if x[66] <= 0.000245:
        if x[62] <= 0.000523:
            if x[27] <= 0.000358:
                return 1.538747
            else:
                return 1.254905
        else:
            if x[54] <= 0.000076:
                return 1.767685
            else:
                return 1.519480
    else:
        if x[118] <= -0.018677:
            if x[11] <= -0.000018:
                return 0.431396
            else:
                return 1.001297
        else:
            if x[56] <= 0.000692:
                return 1.636427
            else:
                return 1.475260


# Elite Tree #17
# Blake Hash: 2fb89af5881a484a7eed64c35e15dcec
# Coherence: 0.901731
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_017(x):
    """Elite Tree - Blake: 2fb89af5..., Coherence: 0.9017"""
    if x[105] <= 0.000068:
        if x[47] <= -0.000632:
            if x[59] <= 0.000063:
                return 1.456762
            else:
                return 1.179987
        else:
            if x[37] <= 0.000159:
                return 1.547335
            else:
                return 1.655930
    else:
        if x[74] <= 0.000745:
            if x[66] <= -0.000014:
                return 1.630292
            else:
                return 1.306669
        else:
            if x[54] <= 0.015190:
                return 1.561223
            else:
                return 1.866762


# Elite Tree #18
# Blake Hash: 9ae87fcf26db57a5404e5f3308b8871c
# Coherence: 0.901317
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_018(x):
    """Elite Tree - Blake: 9ae87fcf..., Coherence: 0.9013"""
    if x[118] <= -0.000759:
        if x[17] <= 0.000090:
            if x[66] <= 0.000001:
                return 1.473024
            else:
                return 1.608083
        else:
            if x[49] <= 0.000049:
                return 1.695995
            else:
                return 2.044271
    else:
        if x[66] <= -0.000232:
            if x[67] <= -0.000354:
                return 1.394297
            else:
                return 1.636093
        else:
            if x[48] <= 0.005395:
                return 1.543702
            else:
                return 1.310562


# Elite Tree #19
# Blake Hash: f20045eba7f6d35c093b0d5e7777b460
# Coherence: 0.895829
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_019(x):
    """Elite Tree - Blake: f20045eb..., Coherence: 0.8958"""
    if x[67] <= -0.000487:
        if x[120] <= -0.048775:
            if x[72] <= -0.000368:
                return 0.105168
            else:
                return 1.079623
        else:
            if x[117] <= 0.000125:
                return 1.654438
            else:
                return 0.365043
    else:
        if x[48] <= -0.014355:
            if x[124] <= -0.000043:
                return 1.654324
            else:
                return 1.150816
        else:
            if x[7] <= -0.006397:
                return 1.668982
            else:
                return 1.542387


# Elite Tree #20
# Blake Hash: a480428d702ded445338d362ce25db11
# Coherence: 0.895500
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_020(x):
    """Elite Tree - Blake: a480428d..., Coherence: 0.8955"""
    if x[47] <= -0.001028:
        if x[118] <= -0.033607:
            if x[124] <= 0.000050:
                return 0.211792
            else:
                return 2.068359
        else:
            if x[67] <= -0.000191:
                return 1.573862
            else:
                return 1.422802
    else:
        if x[73] <= -0.000391:
            if x[53] <= 0.000180:
                return 1.718934
            else:
                return 0.581358
        else:
            if x[43] <= 0.000173:
                return 1.544525
            else:
                return 1.631752


# Elite Tree #21
# Blake Hash: 1559506bf9d74574647bea64dc976b9c
# Coherence: 0.893613
# Generation: 4
# Mutations: 2
# Survival Stages: [2, 3, 4, 5]
def elite_tree_021(x):
    """Elite Tree - Blake: 1559506b..., Coherence: 0.8936"""
    if x[43] <= 0.000179:
        if x[11] <= 0.001073:
            if x[8] <= 0.000498:
                return 1.541757
            else:
                return 1.316916
        else:
            if x[54] <= -0.000123:
                return 0.684769
            else:
                return 1.549036
    else:
        if x[15] <= 0.000156:
            if x[62] <= 0.000047:
                return 1.630555
            else:
                return 1.744102
        else:
            if x[86] <= 0.015347:
                return 1.501720
            else:
                return 1.842638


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
