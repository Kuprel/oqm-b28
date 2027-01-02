"""Recheck the scalar losses with exact rational arithmetic."""
from fractions import Fraction as Q

def require(p):
    if not p:
        raise ValueError("Inconsistent endpoint estimate")

def radius(sites, b):
    c = Q(2669042268556 - 956616302*(sites-7),2**44)
    return c - sites*(b-Q(63,500))**2

def check():
    b = Q(12943,100000)
    require(1/(2+b)==Q(100000,212943)<Q(47,100))
    for sites, root, t, k in (
        (503,Q('0.14174816'),Q('0.27845'),Q('0.07632377')),
        (2299,Q('0.12943235'),Q(1458),Q('1.27248e-8')),
    ):
        require(root>b and radius(sites,root)>0)
        require(radius(sites,Q(12437,100000))>0)
        value = (t*radius(sites,b) - sites*(b-Q(63,500))**2)/(t+t*t)
        require(value>=k>0)
        print(sites, 'sites. Squared-charge coefficient at least',k)
    require(radius(2299,b)>0 and radius(2300,b)<0)
    print('The estimate at 0.126 covers 2299 sites at 0.12943.')

if __name__ == '__main__':
    check()
