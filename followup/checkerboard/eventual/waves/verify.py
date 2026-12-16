"""Certificates for the extrema, means, sign probabilities and examples.
All arithmetic uses the Python standard library. Run with python -B -S verify.py.
"""
from partition import joint, positive, summary
from waves import K, alpha, c, dec, fl, h, lf, lm, m, L, predicted, require, value, weights
from census import census
from peaks import check_price, final_checks


def rational(v):
    return K(v.numerator)/v.denominator


def compare():
    from calc import solve
    print('Examples comparing the small convex program and the phase prediction')
    print('side colour ratio scaled_error predicted_error n_times_difference')
    for n in [81,161,241,321,397,865,10**6,10**10+3,10**25+3]:
        for e in range(1+n%2):
            q = rational(solve(n,e)[0])
            err = n*(q-alpha*n)
            w = predicted(n,e)
            print(n,e,dec(q/n),dec(err),dec(w),dec(n*(err-w),7))
            require(-20<n*(err-w)<20,'finite test of the small program')
    print('PASS sample comparisons. These do not give an effective cutoff.')


def theory():
    require(m==K(-430,36,19,401) and L==K(328,-20,34,1203),'generators')
    require(401*alpha*alpha*alpha-1744*alpha*alpha+2240*alpha-768==0,'cubic')
    require(lf>0 and lf<weights[3] and min(weights)>0,'crossing slopes')
    results={}
    for j,e in [(0,0),(1,0),(1,1)]:
        lo,hi,special,avg = results[j,e]=summary(j,e)
        require(results[j,e]==summary(j+2,e,False),'period')
        require(special < (K(-20231)/10000 if j==0 else K(-19)/10),'odd quarter')
        if j==0:
            require(hi< -1,'all even phases below -1')
        else:
            require(hi>0 and lo < 0,'both signs')
    target = -2*(sum(weights)+c)/3
    require(results[1,1][3]==target-4*lf*52/45,'thin mean')
    require(results[0,0][3]==target+lm/3,'even mean')
    require(8*(-5*weights[2]/48+(sum(weights)-weights[2]-c)/12)<K(-164)/100,
            'quarter bound')
    corners = []
    for i in range(16):
        z=value(K(i)/8,K(1)/4,0,0)
        require(z==value(K(i+8)/8,K(1)/4,0,0),'quarter vertex repetition')
        corners.append(z)
    require(max(corners)==results[0,0][2],'quarter maximum')
    print('Quarter vertices',*(dec(x,7) for x in corners[:8]))
    print('PASS extrema and quantifiers on both residues of each parity')
    win,gain=joint()
    require(joint(3)==(win,gain),'joint law check')
    print('Relative area with thin > fat',dec(win,15))
    print('Mean gain of taking the better colour over fat',dec(gain,15))
    print('Exact thin winning area fraction',win)
    require(K(466022505916)/10**12<win<K(466022505918)/10**12,'comparison')
    for e,left,right in [(0,1353807813,1353807839),(1,740974657,740974673)]:
        lo,hi=positive(e,14)
        require(K(left)/10**11 < lo <= hi < K(right)/10**11,'probability bounds')
        print('Positive relative area colour',e,'between',f'{left}/10^11','and',f'{right}/10^11')
    print('PASS certified areas by affine upper and lower bounds')


if __name__ == '__main__':
    theory()
    compare()
    final_checks()
    census(check_price)
    print('PASS finite and exceptional price comparisons')
