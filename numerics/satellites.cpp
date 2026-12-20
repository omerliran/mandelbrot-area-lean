// Discovery only. The integer checker ignores every estimate made here.
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
using C = std::complex<double>;
using std::abs;
using std::norm;
const double pi = std::acos(-1.);
struct Taylor {
  C f, d, g, e, h;
};
bool eval(C z, C c, int p, Taylor &r) {
  C d = 1., g = 0., e = 0., h = 0.;
  for (int j = 0; j < p; j++) {
    if (!(norm(z) < 6.))
      return false;
    h = 2. * (z * h + g * d);
    e = 2. * (z * e + d * d);
    g = 2. * z * g + 1.;
    d = 2. * z * d;
    z = z * z + c;
  }
  r = {z, d, g, e, h};
  return true;
}
bool solve(C &z, C &c, int p, C w, C &vel) {
  Taylor v;
  for (int m = 0; m < 13; m++) {
    if (!eval(z, c, p, v))
      return false;
    C a = v.d - 1., b = v.f - z, f = v.d - w, det = a * v.h - v.g * v.e;
    if (!(norm(det) > 1e-14))
      return false;
    C dz = (b * v.h - v.g * f) / det, dc = (a * f - v.e * b) / det;
    z -= dz;
    c -= dc;
    if (norm(dc) < 2.5e-30 && norm(dz) < 1.e-22 && norm(f) < 4.e-9) {
      vel = a / det;
      return true;
    }
  }
  return false;
}
bool landing(C &c, int p, double &area) {
  for (int l = 0; l < 16; l++) {
    C z = c, g = 1., t = 2.;
    double lo = norm(z);
    for (int j = 1; j < p; j++) {
      if (!(norm(z) < 6.))
        return false;
      lo = std::min(lo, norm(z));
      g = 2. * z * g + 1.;
      t = 2. * z * t;
      z = z * z + c;
    }
    C step = z / g;
    c -= step;
    if (norm(step) < 4.e-30 && norm(z) < .02 * lo) {
      area = pi / norm(g * t);
      return std::isfinite(area) && area > 0.;
    }
  }
  return false;
}
struct Parent {
  int p;
  C c, u1, u2, a1, a2;
  bool init(int pp, C cp, C aa, C bb, bool derive) {
    p = pp;
    c = cp;
    a1 = aa;
    a2 = bb;
    Taylor v;
    if (!eval(0., c, p, v))
      return false;
    u1 = 1. / v.e;
    if (derive) {
      a1 = u1 / v.g;
      a2 = 0.;
    }
    // Second coefficient of z(t). Differentiate log of the
    // product of the noncritical entries at t=0.
    C s = 0., z = c, d = 1.;
    for (int j = 1; j < p; j++) {
      s += d / z;
      d = 2. * z * d + 1.;
      z = z * z + c;
    }
    u2 = -a1 * u1 * s;
    return true;
  }
  bool child(C w, int q, C &b, double &scale) {
    C r = c + w * (a1 + w * a2), z = w * (u1 + w * u2), v;
    if (p == 1) {
      r = w * .5 - w * w * .25;
      v = .5 * (1. - w);
    } else if (p == 2) {
      r = -1. + w * .25;
      v = .25;
    } else if (!solve(z, r, p, w, v) || norm(r - c) > 16. * norm(a1)) {
      z = 0.;
      r = c;
      for (int j = 1; j <= 6; j++)
        if (!solve(z, r, p, (j / 6.) * w, v))
          return false;
    }
    C scaleVec = w * v / (double(q) * q);
    b = r + scaleVec;
    scale = pi * norm(scaleVec);
    return scale > 0.;
  }
};
int main(int argc, char **argv) {
  bool derive = argc == 6 && std::string(argv[5]) == "--offspring";
  if (argc != 5 && !derive)
    return 2;
  double low = std::atof(argv[1]), high = std::atof(argv[2]);
  int minp = std::atoi(argv[3]), maxp = std::atoi(argv[4]);
  int p;
  double x, y, a, b, d, f, k, g, h, t, u;
  long long nt = 0, ok = 0;
  double out = 0, loss = 0;
  long long work = 0;
  if (!(low > 0 && high > low && minp >= 1 && maxp > minp && maxp <= 65536))
    return 2;
  g = 0.;
  h = 0.;
  t = 0.;
  u = 0.;
  while (derive ? std::scanf("%d%lf%lf%lf", &p, &x, &y, &a) == 4
                : std::scanf("%d%lf%lf%lf%lf%lf%lf%lf%lf%lf%lf%lf", &p, &x, &y,
                             &a, &b, &d, &f, &k, &g, &h, &t, &u) == 12) {
    if (p < 1 || p > 65536)
      return 2;
    if (derive && (2 * p > maxp || a < 32. * p * low))
      continue;
    Parent P;
    if (!P.init(p, {x, y}, {g, h}, {t, u}, derive))
      continue;
    for (int q = std::max(2, minp / p + 1); q * p <= maxp; q++) {
      const double cost = a / (q * double(q) * q * q * q * p);
      if (cost < low)
        break;
      if (cost >= high)
        continue;
      for (int j = 1; j < q; j++) {
        if (y == 0. && j > q - j)
          break;
        if (std::gcd(q, j) > 1)
          continue;
        C w = std::polar(1., 2 * pi * j / q), b0;
        if (q == 2)
          w = -1.;
        double ref = 0., v = 0.;
        ++nt;
        if (!P.child(w, q, b0, ref) || !landing(b0, p * q, v) ||
            !(v > .001 * ref && v < 100. * ref)) {
          loss += ref;
          continue;
        }
        ++ok;
        out += v;
        work += p * q;
        std::printf("%d %.17g %.17g %.16g\n", p * q, b0.real(),
                    std::abs(b0.imag()), v);
      }
    }
  }
  std::fprintf(stderr, "tried %lld ok %lld raw %.12g loss %.12g steps %lld\n",
               nt, ok, 2 * out, 2 * loss, work);
}
