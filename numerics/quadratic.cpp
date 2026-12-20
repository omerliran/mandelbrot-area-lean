// Lower bound from the first two inverse-multiplier coefficients.
// Integer complex centers use Q60 for the orbit and Q32 for D and A,
// and Q16 for C and H. See README for the orbit and area identities.
// A binary64 square root only proposes an upper bound. Integer comparisons
// certify every proposal. Failure at any step rejects the row.
#include "proposal.hpp"
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <gmpxx.h>
#include <iomanip>
#include <iostream>
static_assert(sizeof(unsigned long) >= 8);
using S = std::int64_t;
using U = std::uint64_t;
using W = unsigned __int128;
using T = __int128;
constexpr U M = U(1) << 32, Cap = U(1) << 61;
struct V {
  S x, y;
  W sq() const { return W(T(x) * x) + W(T(y) * y); }
  // Call on pairs with length at most 2^63.
  U upper() const {
    double a = x, b = y;
    double r = std::sqrt(a * a + b * b);
    if (!(r >= 0 && r <= 1.1e19))
      return 0;
    U m = static_cast<U>(r);
    m += 1 + (m >> 49);
    return m < (U(1) << 62) && W(m) * m >= sq() ? m : 0;
  }
};
bool reduced(T x, T y, V &z) {
  if (x <= -T(Cap) || x >= T(Cap) || y <= -T(Cap) || y >= T(Cap))
    return false;
  z = {S(x), S(y)};
  return true;
}

// A disk on the current integer grid. h is an upper bound on |mid|.
struct Disk {
  V mid;
  U e, h;
  bool init(T x, T y, W r) {
    if (r >= Cap || !reduced(x, y, mid))
      return false;
    e = U(r);
    h = mid.upper();
    return h > 0;
  }
};
// Return 2^-shift times the complex product on the integer grid.
// Each midpoint coordinate loses <1 from rounding. Two further units
// cover the Euclidean displacement and the lost radius fraction.
template <int shift> bool product(const Disk &x, const Disk &y, Disk &z) {
  T re = (T(x.mid.x) * y.mid.x - T(x.mid.y) * y.mid.y) >> shift;
  T im = (T(x.mid.y) * y.mid.x + T(x.mid.x) * y.mid.y) >> shift;
  W rad = (W(x.h) * y.e + W(y.h) * x.e + W(x.e) * y.e) >> shift;
  return z.init(re, im, rad + 3);
}
template <int sa, int sb>
bool sumprod(const Disk &x, const Disk &y, const Disk &u, const Disk &v,
             Disk &z) {
  T re = ((T(x.mid.x) * y.mid.x - T(x.mid.y) * y.mid.y) >> sa) +
         ((T(u.mid.x) * v.mid.x - T(u.mid.y) * v.mid.y) >> sb);
  T im = ((T(x.mid.y) * y.mid.x + T(x.mid.x) * y.mid.y) >> sa) +
         ((T(u.mid.y) * v.mid.x + T(u.mid.x) * v.mid.y) >> sb);
  W ra = (W(x.h) * y.e + W(y.h) * x.e + W(x.e) * y.e) >> sa;
  W rb = (W(u.h) * v.e + W(v.h) * u.e + W(u.e) * v.e) >> sb;
  return z.init(re, im, ra + rb + 6);
}

using Big = mpz_class;
Big nat(U x) { return Big((unsigned long)x); }
Big integer(S x) { return Big((long)x); }
Big normFloor(const Big &x, const Big &y) {
  Big sq = x * x + y * y, z;
  mpz_sqrt(z.get_mpz_t(), sq.get_mpz_t());
  return z;
}
struct Box {
  Big x, y, r, h;
  explicit Box(const Disk &d)
      : x(integer(d.mid.x)), y(integer(d.mid.y)), r(nat(d.e)), h(nat(d.h)) {}
  Box(Big a, Big b, Big c) : x(a), y(b), r(c), h(normFloor(x, y) + 1) {}
  Box operator*(const Box &b) const {
    return Box(x * b.x - y * b.y, x * b.y + y * b.x,
               h * b.r + b.h * r + r * b.r);
  }
};
Big area(const Disk &d, const Disk &a, const Disk &f, const Disk &h) {
  // Numerator D^2 A^2 in Q128 plus twice AC+D H in Q48.
  Box D(d), A(a), C(f), H(h);
  Box p = D * D * A * A, q = A * C, w = D * H;
  Big x = p.x + ((q.x + w.x) << 81);
  Big y = p.y + ((q.y + w.y) << 81);
  Big r = p.r + ((q.r + w.r) << 81);
  Big t = normFloor(x, y) - r;
  Big ad = (A.h + A.r) * (D.h + D.r);
  Big sq = ad * ad;
  Big v = (Big(1) << 248) / sq;
  if (t > 0)
    v += ((t * t) << 247) / (sq * sq * sq);
  return v;
}
bool certify(int p, V m, U R, Big &lower) {
  Disk z, D, A, C, H;
  if (!z.init(m.x, m.y, R) || !D.init(M, 0, 0) || !A.init(2 * M, 0, 0) ||
      !C.init(0, 0, 0) || !H.init(0, 0, 0))
    return false;
  U e0 = 0;
  for (int j = 1; j < p; j++) {
    if (z.mid.sq() <= W(z.e) * z.e)
      return false;
    if (!sumprod<59, 47>(z, H, A, D, H) || !sumprod<59, 48>(z, C, D, D, C))
      return false;
    if (!product<59>(z, A, A))
      return false;
    T x = z.mid.x, y = z.mid.y;
    T dx = ((x * D.mid.x - y * D.mid.y) >> 59) + M;
    T dy = (y * D.mid.x + x * D.mid.y) >> 59;
    W db = ((W(z.h + z.e) * D.e + W(z.e) * D.h) >> 59) + 3;
    if (!D.init(dx, dy, db))
      return false;
    W ne = ((W(2 * z.h + z.e) * z.e) >> 60) + 3 + R;
    W nf = ((W(2 * z.h + e0) * e0) >> 60) + 3;
    if (nf >= Cap ||
        !z.init(((x * x - y * y) >> 60) + m.x, ((x * y) >> 59) + m.y, ne))
      return false;
    e0 = U(nf);
  }
  if (z.mid.sq() > W(z.e) * z.e)
    return false;
  W q = ((W(z.h) + e0) * M) / R + D.e;
  if (q >= U(1) << 63 || (q + 1) * (q + 1) > D.mid.sq())
    return false;
  lower = area(D, A, C, H);
  return lower > 0;
}
int main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  S p;
  double x, y, proposal;
  while (std::cin >> std::ws && !std::cin.eof()) {
    if (!(std::cin >> p) || !proposal_value(std::cin, x) ||
        !proposal_value(std::cin, y) || !proposal_value(std::cin, proposal))
      return 2;
    if (p < 1 || p > 65536 || !(std::abs(x) < 2. && std::abs(y) < 2.))
      return 2;
    V m{S(std::ldexp(x, 60)), S(std::ldexp(std::abs(y), 60))};
    bool ok = false;
    Big s;
    for (int r : {49, 46, 42, 38, 35}) {
      if (!certify(int(p), m, U(1) << (60 - r), s))
        continue;
      std::cout << p << " " << m.x << " " << m.y << " " << s << " " << r
                << "\n";
      ok = true;
      break;
    }
    if (!ok)
      std::cerr << p << " " << std::scientific << std::setprecision(17) << x
                << " " << y << " 2\n";
  }
  return std::cin.eof() && !std::cin.bad() && std::cout && std::cerr ? 0 : 3;
}
