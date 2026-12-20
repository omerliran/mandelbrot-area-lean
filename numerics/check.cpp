#include <algorithm>
#include <cmath>
#include <gmpxx.h>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

// Complex disks in units of 2^-bits. Only the proposal of a Newton
// seed and the choice of Taylor degree use floating point.
using I = mpz_class;
using std::vector;
const I unit = 1;
int bits;
I L, oneSq;
void scale(int m) {
  bits = m;
  L = unit << m;
  oneSq = L * L;
}
struct Lost {};
I root(const I &n) {
  I y;
  mpz_sqrt(y.get_mpz_t(), n.get_mpz_t());
  return y;
}
struct Disc {
  I x = 0, y = 0, e = 0;
  I sq() const { return x * x + y * y; }
  I rad() const { return root(sq()) + 1; }
  I hi() const { return rad() + e; }
  I lo() const { return root(sq()) - e; }
  Disc dbl() const { return {2 * x, 2 * y, 2 * e}; }
  Disc operator+(const Disc &a) const { return {x + a.x, y + a.y, e + a.e}; }
  Disc operator-(const Disc &a) const { return {x - a.x, y - a.y, e + a.e}; }
  Disc operator*(const Disc &a) const {
    if (e > (L << 192) || a.e > (L << 192))
      throw Lost{};
    I err = e * a.e;
    if (e != 0)
      err += e * a.rad();
    if (a.e != 0)
      err += a.e * rad();
    // Each truncated coordinate contributes less than one error unit.
    return {(x * a.x - y * a.y) >> bits, (x * a.y + y * a.x) >> bits,
            (err >> bits) + 3};
  }
  Disc operator/(const Disc &a) const {
    I d = a.sq(), r = root(d) - a.e;
    if (r <= 0)
      throw Lost{};
    Disc q{((x * a.x + y * a.y) << bits) / d, ((y * a.x - x * a.y) << bits) / d,
           0};
    // q differs by <2 units from the exact midpoint quotient.
    // Its displacement when both inputs vary is at most
    // (e*L + a.e * (|q|+2))/(|a.mid|-a.e).
    q.e = (e * L + a.e * (q.rad() + 2)) / r + 3;
    return q;
  }
  Disc mid() const { return {x, y, 0}; }
};
Disc one() { return {L, 0, 0}; }
// Uncertified acceleration for Newton iterations.
Disc prod(const Disc &a, const Disc &b) {
  return {(a.x * b.x - a.y * b.y) >> bits, (a.x * b.y + a.y * b.x) >> bits, 0};
}
Disc refine(int p, Disc m, int radiusBit) {
  for (int j = 0; j < 12; j++) {
    Disc z = m, d = one();
    for (int i = 1; i < p; i++) {
      if (z.sq() > 9 * oneSq)
        throw Lost{};
      d = prod(z, d).dbl() + one();
      z = prod(z, z) + m;
    }
    Disc step = (z / d).mid();
    m = m - step;
    if (step.rad() < (L >> (radiusBit + 4)))
      break;
  }
  return m;
}

// Z[j] encloses the jth iterate of zero. D[j] is its parameter
// derivative. A[j] is the second derivative in the initial point.
struct Orbit {
  vector<Disc> Z, D, A;
  int p;
  Orbit(int period, const Disc &m, int radiusBit)
      : Z(period + 1), D(period + 1), A(period + 1), p(period) {
    Disc b = m, f = m;
    b.e = unit << (bits - radiusBit);
    Z[1] = b;
    D[1] = one();
    A[1] = one().dbl();
    for (int j = 1; j < p; j++) {
      if (Z[j].hi() > 3 * L || Z[j].lo() <= 0)
        throw Lost{};
      f = f * f + m;
      D[j + 1] = (Z[j] * D[j]).dbl() + one();
      A[j + 1] = (Z[j] * A[j]).dbl();
      Z[j + 1] = Z[j] * Z[j] + b;
    }
    // For G(w)=f_w^p(0) and center d of D[p], the contraction
    // w -> w-G(w)/d preserves the disk and has Lipschitz bound
    // D[p].e/|d| < 1. Earlier iterates miss zero throughout.
    if (f.hi() * L >= b.e * D[p].lo() || A[p].lo() <= 0 || Z[p].lo() > 0)
      throw Lost{};
  }
  I lower(int K, int &used, bool linear, int grid) const {
    if (K == 1 && linear) {
      used = 1;
      I b = A[p].hi() * D[p].hi();
      return ((oneSq * oneSq) << grid) / (b * b);
    }
    vector<vector<Disc>> z(1), v(1);
    I r = 0;
    used = 0;
    // g(t) is the inverse multiplier and u(t) is the periodic
    // point through zero. z and v are the iterates of u and their
    // initial-point derivatives, evaluated at parameter g(t).
    try {
      for (int k = 1; k <= K; k++) {
        z.emplace_back(p + 1);
        v.emplace_back(p + 1);
        for (int i = 1; i < k; i++)
          z[k][1] = z[k][1] + z[i][0] * z[k - i][0];
        for (int j = 1; j < p; j++) {
          Disc x{}, y{};
          if (j > 1 || k > 1) {
            x = (Z[j] * z[k][j]).dbl();
            y = Z[j] * v[k][j];
          }
          for (int i = 1; i < k; i++) {
            x = x + z[i][j] * z[k - i][j];
            y = y + z[i][j] * v[k - i][j];
          }
          z[k][j + 1] = x;
          v[k][j + 1] = y.dbl();
        }
        Disc u = ((k == 1 ? one() : Disc{}) - v[k][p]) / A[p];
        Disc g = (u - z[k][p]) / D[p];
        I b = g.lo();
        if (b > 0)
          r += ((k * b * b) << grid) / oneSq;
        used = k;
        if (k == K)
          break;
        z[k][0] = u;
        // The initial-point derivative is 1 at j=0 for every
        // multiplier. Its coefficient at k>0 is zero.
        for (int j = 1; j < p; j++) {
          z[k][j] = z[k][j] + D[j] * g;
          v[k][j] = v[k][j] + A[j] * u;
        }
      }
    } catch (Lost const &) {
    }
    return r;
  }
};

int main(int argc, char **argv) {
  const bool linear = argc == 2 && std::string(argv[1]) == "--linear";
  const bool inventory = argc == 2 && std::string(argv[1]) == "--inventory";
  if (argc != 1 && !linear && !inventory)
    return 2;
  std::cin.tie(nullptr);
  std::ios::sync_with_stdio(false);
  int p, k;
  double x, y;
  const int rad = 108;
  while (std::cin >> p >> x >> y >> k) {
    bool ok = false;
    if (p < 1 || p > 65536 || k < 1 || k > 64 ||
        !(std::abs(x) <= 2.1 && std::abs(y) <= 2.1))
      return 2;
    for (int precision : {192, 320, 512}) {
      try {
        scale(precision);
        Disc m = refine(p, Disc{I(std::ldexp(x, bits)), I(std::ldexp(y, bits))},
                        rad);
        if (m.y < 0)
          m.y = -m.y;
        Orbit a(p, m, rad);
        int used = 0;
        I r = a.lower(k, used, linear, inventory ? 192 : 120);
        if (used == 0 || r == 0)
          throw Lost{};
        // Keep the fine-grid output incompatible with the ordinary merger.
        if (inventory)
          std::cout << "Q192 ";
        std::cout << p << " " << (m.x >> (bits - 80)) << " "
                  << (m.y >> (bits - 80)) << " " << r << " " << used << " "
                  << bits << "\n";
        ok = true;
        break;
      } catch (Lost const &) {
      }
    }
    if (!ok) {
      std::cerr << p << " " << std::setprecision(17) << x << " " << y << " "
                << k << "\n";
      return 4;
    }
  }
  return std::cin.eof() ? 0 : 3;
}
