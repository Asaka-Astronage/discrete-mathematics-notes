"""Entropy increases of nine finite lattice distributions (floating point, nats)."""
from math import comb
import numpy as np

def entropy(masses):
    p = masses[masses > 0]
    return float(-(p*np.log(p)).sum())

def report(label, masses):
    p = masses/masses.sum()
    shape = tuple(2*k-1 for k in p.shape)
    transform = np.fft.rfft2(p, s=shape, axes=(0,1))
    convolution = np.fft.irfft2(transform**2, s=shape, axes=(0,1))
    convolution = np.maximum(convolution,0)
    convolution /= convolution.sum()
    x,y = np.indices(p.shape)
    projected = []
    for a in range(-3,4):
        for b in range(-3,4):
            if a or b:
                phi = (a*x+b*y).ravel()
                projected.append(entropy(np.bincount(phi-phi.min(),weights=p.ravel())))
    print(f'{label:28} {entropy(p):.4f} {entropy(convolution)-entropy(p):.4f} {min(projected):.4f}')

def binomial(n):
    return np.array([comb(n,k)/2**n for k in range(n+1)])

def main():
    print('distribution                 H(X)   increment  min projection (48 coefficient pairs)')
    for k in (60,6,1):
        report(f'Bin(60) x Bin({k})',np.outer(binomial(60),binomial(k)))
    x,y = np.meshgrid(np.arange(-40,41),np.arange(-40,41),indexing='ij')
    for rho in (0,.9,.99):
        report(f'Gaussian grid rho={rho:g}',np.exp(-(x*x-2*rho*x*y+y*y)/(128*(1-rho*rho))))
    p = np.zeros((61,3))
    p[:,0] = binomial(60)
    p[30,2] = .01
    report('line plus point (1/101)',p)
    for k in (30,3):
        report(f'uniform 30 x {k}',np.ones((30,k)))

if __name__ == '__main__':
    main()
