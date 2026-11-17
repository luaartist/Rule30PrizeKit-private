row=1; rows=[row]
for t in range(1200):
    nxt=(row<<1)^(row|(row>>1)); nxt&=~1
    if (t+1)%2==0: nxt|=1
    row=nxt; rows.append(row)
for t in list(range(270,330))+list(range(1000,1040)):
    print(t, ''.join('#' if (rows[t]>>p)&1 else '.' for p in range(0,60)))
