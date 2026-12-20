// Proposal stage. Trace a level curve of f_c^p(0) around the upper
// half-plane and apply Newton's method toward zero at sampled angles.
// The root certificate and the degree comparison are separate.
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <utility>
#include <vector>

using Z = std::complex<double>;
using std::norm;
static int period;
static std::set<std::pair<long long, long long>> seen;
static int real_count;
static double smallest, area;

static bool eval(Z c, Z &z, Z &d, double &low) {
  z = c;
  d = 1.;
  low = 1.;
  for (int j = 1; j < period; ++j) {
    double v = norm(z);
    if (!(v < 512.))
      return false;
    low = std::min(low, v);
    d = 2. * z * d + 1.;
    z = z * z + c;
  }
  return norm(d) > 0.;
}

static bool newton(Z &c, Z target, int limit, bool seek) {
  for (int i = 0; i < limit; ++i) {
    Z z, d;
    double low;
    if (!eval(c, z, d, low))
      return false;
    Z step = (z - target) / d;
    c -= step;
    if (norm(step) < 2.e-31) {
      if (!seek)
        return true;
      if (!(norm(z) < .01 * low) || !(norm(c) < 4.01))
        return false;
      c = {c.real(), std::abs(c.imag())};
      if (c.imag() < 1.e-14)
        c = {c.real(), 0.};
      if (!seen.emplace(std::llround(c.real() * 1.e13),
                        std::llround(c.imag() * 1.e13)).second)
        return true;
      Z u = c, a = 2.;
      for (int j = 1; j < period; ++j) {
        a *= 2. * u;
        u = u * u + c;
      }
      double v = std::acos(-1.) / norm(a * d);
      if (!c.imag())
        ++real_count;
      area += v * (c.imag() ? 2 : 1);
      smallest = std::min(smallest, v);
      std::printf("%d %.17g %.17g %.17g\n", period, c.real(), c.imag(), v);
      return true;
    }
  }
  return false;
}

int main(int argc, char **argv) {
  if (argc != 5)
    return 2;
  int lo = std::atoi(argv[1]), hi = std::atoi(argv[2]);
  int steps = std::atoi(argv[3]), samples = std::atoi(argv[4]);
  if (lo < 2 || lo > hi || hi > 27 || steps < 4 || steps > 1024 ||
      samples < 1 || steps % samples)
    return 2;
  std::vector<Z> ring;
  constexpr double radius = 6.;
  for (int j = 0; j < steps; ++j)
    ring.push_back(std::polar(radius, 2. * std::acos(-1.) * j / steps));
  long long num[28]{};
  num[1] = 1;
  for (period = 2; period <= hi; ++period) {
    num[period] = 1LL << (period - 1);
    for (int i = 1; i < period; ++i)
      if (period % i == 0)
        num[period] -= num[i];
    if (period < lo)
      continue;
    real_count = 0;
    area = 0.;
    smallest = 10.;
    seen.clear();
    double left = 0., right = radius;
    for (int j = 0; j < 100; ++j) {
      double x = .5 * (left + right);
      Z y, d;
      double low;
      if (eval(x, y, d, low) && y.real() < radius)
        left = x;
      else
        right = x;
    }
    Z c(left);
    long long end = (1LL << (period - 2)) * steps;
    for (long long j = 0; j <= end; ++j) {
      if (!newton(c, ring[j % steps], 16, false)) {
        std::fprintf(stderr, "lost curve at period %d step %lld\n", period, j);
        return 3;
      }
      if (!(j % (steps / samples))) {
        Z start = c;
        newton(start, 0., 48, true);
      }
    }
    long long count = 2 * (long long)seen.size() - real_count;
    std::fprintf(stderr, "%d %lld of %lld real %d min %.5g rough %.12g end %.9g %.4g\n",
                 period, count, num[period], real_count, smallest, area,
                 c.real(), c.imag());
  }
  return std::ferror(stdout) ? 3 : 0;
}
