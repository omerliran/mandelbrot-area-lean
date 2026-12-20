// Discovery only. Every output is a seed for the separate integer checker.
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
using C = std::complex<double>;
const double pi = acos(-1.);
const int pp = 520, kk = 31;
C X[pp][kk], V[pp][kk], S[pp], D[pp];
void solve(C c, int p, int n) {
  C val = 0, der = 0;
  for (int l = 0; l < 12; l++) {
    der = 0;
    val = 0;
    for (int j = 0; j < p; j++) {
      der = 2. * val * der + 1.;
      val = val * val + c;
    }
    C step = val / der;
    c -= step;
    if (fabs(real(step)) + fabs(imag(step)) < 2.e-16)
      break;
  }
  D[1] = 2.;
  double smallest = 9.;
  for (int j = 0; j < p; j++) {
    C x = X[j][0];
    if (j) {
      D[j + 1] = 2. * x * D[j];
      smallest = std::min(smallest, abs(x));
    }
    S[j + 1] = 2. * x * S[j] + 1.;
    X[j + 1][0] = x * x + c;
  }
  if (!(abs(X[p][0]) < 1.e-5 && smallest >= 1.e-9)) {
    fprintf(stderr, "skip %d %.15g %.15g\n", p, c.real(), c.imag());
    return;
  }
  double total = 0, pr = 0, axis = 0, d2 = 0;
  C jets[kk] = {};
  for (int k = 1; k <= n; k++) {
    for (int j = 0; j < p; j++) {
      C *x = X[j], *v = V[j];
      C z = x[0] * x[k] * 2., b = x[0] * v[k];
      for (int l = 1; l < k; ++l) {
        z += x[l] * x[k - l];
        b += x[l] * v[k - l];
      }
      X[j + 1][k] = z;
      V[j + 1][k] = b * 2.;
    }
    C u = ((k == 1 ? 1. : 0.) - V[p][k]) / D[p];
    C g = (u - X[p][k]) / S[p];
    X[0][k] = u;
    for (int j = 1; j <= p; j++) {
      X[j][k] += S[j] * g;
      V[j][k] += D[j] * u;
    }
    jets[k] = g;
    total += k * norm(g);
    pr += k * real(g * g);
    axis += norm(g) * k * k;
    if (k < 3)
      d2 = total;
  }
  for (int k = 1; k <= n; k++)
    X[0][k] = 0;
  if (!(total > 0 && total < 3. * norm(jets[1]))) {
    fprintf(stderr, "bad jet %d %.15g %.15g\n", p, c.real(), c.imag());
    return;
  }
  printf(
      "%d %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g %.17g\n",
      p, c.real(), c.imag(), total * pi, norm(jets[1]) * pi, d2 * pi, pr * pi,
      axis * pi, jets[1].real(), jets[1].imag(), jets[2].real(),
      jets[2].imag());
}
int main() {
  int p;
  double x, y;
  char header[500];
  if (!fgets(header, sizeof header, stdin))
    return 1;
  int degree = 9;
  while (scanf("%d%lf%lf", &p, &x, &y) == 3) {
    if (!(p >= 1 && p < pp))
      return 2;
    solve(C(x, y), p,
          std::min(kk - 1, std::max(degree, p <= 20    ? 20
                                            : p <= 48  ? 9
                                            : p <= 100 ? 6
                                                       : 3)));
  }
}
