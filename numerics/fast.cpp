// Lower bound from the first inverse-multiplier coefficient.
// Integer complex centers use Q60 for the orbit and Q32 for derivatives.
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
constexpr U L = U(1) << 60, M = U(1) << 32, Cap = U(1) << 61;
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
// Error for the parameter derivative uses the same midpoint for both
// disks. R and e are Q60 radii, d and b are Q32.
bool certify(int p, V m, U R, U &upperD, U &upperA) {
  V z = m, D{S(M), 0};
  U e0 = 0, e = R, b = 0, A = 2 * M;
  for (int j = 1; j < p; j++) {
    U t = z.upper();
    if (!t || z.sq() <= W(e) * e)
      return false;
    U h = D.upper();
    if (!h)
      return false;
    // Center coordinates, both errors and A are bounded by Cap at the
    // start of a step. t+e < 2^63, h < 2^62.
    U u = t + e;
    if (u >= U(1) << 63)
      return false;
    W nb = ((W(u) * b + W(e) * h) >> 59) + 3;
    W na = (W(u) * A >> 59) + 1;
    W ne = ((W(2 * t + e) * e) >> 60) + 3 + R;
    W nf = ((W(2 * t + e0) * e0) >> 60) + 3;
    if (nb >= Cap || na >= Cap || ne >= Cap || nf >= Cap)
      return false;
    b = U(nb);
    A = U(na);
    e = U(ne);
    e0 = U(nf);
    T dr = ((T(z.x) * D.x - T(z.y) * D.y) >> 59) + M;
    T di = (T(z.x) * D.y + T(z.y) * D.x) >> 59;
    T zr = ((T(z.x) * z.x - T(z.y) * z.y) >> 60) + m.x;
    T zi = ((T(z.x) * z.y) >> 59) + m.y;
    if (!reduced(dr, di, D) || !reduced(zr, zi, z))
      return false;
  }
  U h = D.upper(), v = z.upper();
  if (!h || !v || z.sq() > W(e) * e)
    return false;
  // q = floor((|midpoint residual|+e0)*M/R)+b.
  // If (q+1)^2 <= |D|^2 then residual < R*(|D|-b)/M.
  W q = ((W(v) + e0) * M) / R + b;
  if (q >= U(1) << 63 || (q + 1) * (q + 1) > D.sq())
    return false;
  upperD = h + b;
  upperA = A;
  return true;
}
int main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  S p;
  double x, y, proposal;
  mpz_class n = mpz_class(1) << 248;
  while (std::cin >> std::ws && !std::cin.eof()) {
    if (!(std::cin >> p) || !proposal_value(std::cin, x) ||
        !proposal_value(std::cin, y) || !proposal_value(std::cin, proposal))
      return 2;
    if (p < 1 || p > 65536 || !(std::abs(x) < 2. && std::abs(y) < 2.))
      return 2;
    V m{S(std::ldexp(x, 60)), S(std::ldexp(std::abs(y), 60))};
    bool ok = false;
    U a = 0, d = 0;
    for (int r : {43, 38, 47, 35}) {
      if (!certify(int(p), m, U(1) << (60 - r), d, a))
        continue;
      mpz_class den = mpz_class((unsigned long)d) * (unsigned long)a;
      mpz_class s = n / (den * den);
      if (s == 0)
        break;
      // Exact Q60 midpoint, integer lower area numerator and disk exponent.
      std::cout << p << " " << m.x << " " << m.y << " " << s << " " << r
                << "\n";
      ok = true;
      break;
    }
    if (!ok)
      std::cerr << p << " " << std::scientific << std::setprecision(17) << x
                << " " << y << " 1\n";
  }
  return std::cin.eof() && !std::cin.bad() && std::cout && std::cerr ? 0 : 3;
}
