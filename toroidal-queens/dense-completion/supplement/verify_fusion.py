"""Check the 525 distinct attacking/equal pairs in each saved union certificate."""
import numpy as np
it=np.load('logs/fusion_matches.npz')
boards=it['boards'];pairs=it['matches']
assert boards.shape==(5,525,3) and pairs.shape==(4250,525)
assert it['cases'].shape == (4250,5)
for board in boards:
    assert len(set(map(tuple,board)))==525
    delta=(board[:,None]-board[None,:])%25
    lens=np.minimum(delta,25-delta)
    same=np.all((lens==0)|(lens==lens.max(axis=2)[:,:,None]),axis=2)
    assert np.array_equal(same,np.eye(525,dtype=bool))
for (a,b,x,y,z),mate in zip(it['cases'],pairs,strict=True):
    assert np.array_equal(np.sort(mate),np.arange(525))
    diff=(boards[a,mate]-boards[b]-(x,y,z))%25
    lens=np.minimum(diff,25-diff)
    assert np.all((lens==0)|(lens==lens.max(axis=1)[:,None]))
print(len(pairs),'matchings of size 525 checked against physical distances')
