"""Independent recomputation of Theorem B's recurrence and every numerical side condition.
H_3=4, H_4=14, and for d>=5 (m=d-1):
 H_d = M_m + min{ M_{m-2}, 3(H_{d-1}+1)-1-M_m, floor((M_m-2^m-m-1)/(m-1)) }.
Checks for every d and every h in the claimed range:
 (a) h<M_m branch:  M_m<3k and 2^m<2k  (k=H_{d-1}+1)
 (b) recurrence branch h=M_m+s: h<3k, s<=M_{m-2}<D_m, h>2^m+m(s+1)
 (c) small-prime reduction: H_d<=15*3^(d-4)-1 < 2*3^(d-2) (3|n) and < 5*5^(d-3) (5|n)
     [and directly H_d < 2*n^(d-2) for n=3,9,15 and H_d < 5*n^(d-3) for n=5,25,35]
 (d) uniqueness margin H_d < M_d
 (e) bonus even n>=4: deficit >= n^(d-2) (each planar 2-slice deficit>=1) > H_d
 (f) d=4: h=13 via recurrence conditions; h=14 equality 2^3+3*2=14.
"""
M=lambda j:(3**j-1)//2
D=lambda m:2*3**(m-3)+M(m-3)
H={3:4,4:14}
for d in range(5,41):
    m=d-1
    H[d]=M(m)+min(M(m-2),3*(H[d-1]+1)-1-M(m),(M(m)-2**m-m-1)//(m-1))
ok=True
for d in range(4,41):
    m=d-1;k=H[d-1]+1
    a=(M(m)<3*k) and (2**m<2*k)
    last=H[d] if d>4 else 13
    # conditions: h<3k and s<=M_{m-2} are monotone increasing in s, h-2^m-m(s+1)=M_m-2^m-m-(m-1)s is decreasing,
    # so checking s=0 and s=smax suffices (also brute-force all s when the range is small)
    smax=last-M(m)
    rng=range(0,smax+1) if smax<10**6 else (0,smax)
    b=all((M(m)+s<3*k) and (s<=M(m-2)<D(m)) and (M(m)+s>2**m+m*(s+1)) for s in rng)
    c=(H[d]<=15*3**(d-4)-1) and (15*3**(d-4)-1<2*3**(d-2)) and (15*3**(d-4)-1<5*5**(d-3))
    c2=all(H[d]<2*nn**(d-2) for nn in (3,9,15,21)) and all(H[d]<5*nn**(d-3) for nn in (5,25,35,55))
    dd=H[d]<M(d)
    e=all(nn**(d-2)>H[d] for nn in (4,6,8,10))
    hd=H[d]>=M(m)
    ok&=a and b and c and c2 and dd and e and hd
    if d<=20: print(f"d={d:2d} H_d={H[d]:>14,d} M_(d-1)={M(m):>14,d} terms=({M(m-2)},{3*(H[d-1]+1)-1-M(m)},{(M(m)-2**m-m-1)//(m-1)}) D_m={D(m)} checks a,b,c,c2,uniq,even,H>=M: {a},{b},{c},{c2},{dd},{e},{hd}")
print("d=4 h=14: 2^3+3*2 =",2**3+3*2,"(equality, so needs extra argument); h=13: 13 > 2^3+3*1 =",2**3+3)
print("all checks d=4..40:",ok)
print("Wave 3 table d=3..12:",[H[d] for d in range(3,13)])
print("H_d / M_(d-1) ratio d=10,20,30,40:",[round(H[d]/M(d-1),4) for d in (10,20,30,40)])
print("third term binds first at d =",min(d for d in range(5,41) if (M(d-1)-2**(d-1)-d)//(d-2)<M(d-3)))
