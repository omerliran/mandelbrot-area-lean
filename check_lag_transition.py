"""Exact identities in the lag transition argument. No area estimates."""

from fractions import Fraction as F


def add(*rows):
    return [sum(row[i] for row in rows if i < len(row))
            for i in range(max(map(len, rows)))]


def scale(t, row):
    return [t*x for x in row]


def product(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def derivative(row):
    return [i*x for i, x in enumerate(row) if i]


def endpoint(j):
    # Combine the two fractions in (3), with polynomials in s=x^2.
    t = j*(j+1)
    left = [(j+1)**2, j*j]
    right = left[::-1]
    num = add(scale(j+1, right), scale(-j, left))
    den = product(left, right)
    assert num == [-t, 3*t+1]
    assert den == [t*t, 2*t*t+4*t+1, t*t]
    diff = add(product(derivative(num), den),
               scale(-1, product(num, derivative(den))))
    assert diff == add(scale((3*t+1)*t*t, [1, 0, -1]),
                       scale(t, [2*t*t+4*t+1, 2*t*t]))
    assert num[0]+F(2, 7)*num[1] <= 0 < num[0]+F(1, 3)*num[1]


def ratio_check():
    # Check the two exact factorizations used in the cusp clocks.
    for h in (F(1, 11), F(1, 71), F(2, 19)):
        q = F(1, 2)
        for _ in range(7):
            q1 = q-q*q+h*h
            assert (q1-h)/(q1+h) == ((q-h)/(q+h)) * ((1-q-h)/(1-q+h))
            s = -q
            u = s*s+h*h
            assert (s+u)**2+h*h == u*((1+s)**2+h*h)
            q = q1


def response_check():
    # Exponential profile a-e exp(-gamma z) with rational sample factors.
    for base in (F(1, 5), F(3, 7), F(9, 10)):
        for loss in (base, base+F(1, 6), F(5, 3)):
            for gamma in (F(1, 37), F(7, 5), F(11, 3)):
                q = base-loss
                left = base-loss*gamma
                right = base-loss/gamma
                assert (left*right-q*q)/(left+right-2*q) == base
                slope, curvature = gamma*loss, -gamma*gamma*loss
                assert q-slope*slope/curvature == base


def main():
    for j in range(1, 65):
        endpoint(j)
    ratio_check()
    response_check()
    print("Endpoint fractions, orbit ratios and local calibration passed.")


if __name__ == "__main__":
    main()
