module

public import MandelbrotArea.OrderBend
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Certificates for a sharper exclusion

Depending on the normalized third visit, cut the normalized squared
interval at 35/100 or 46/100. Both tests use a positive expansion of
a polynomial of degree eight on the relevant real interval.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

namespace Shape

@[expose] public def expected (x k : ℝ) :=
  1+42/100-(1-x)*k/(42/100)^2-41/100*(x^2-k)^2

private def testGap (x k : ℝ) :=
  gain x*expected x k - 1442/1000*(42/100)*(gain x + (x^2-k))

private lemma lower (x : ℝ) (a : 638/1000 ≤ x) (b : x ≤ 725/1000) :
    0 ≤ testGap x (35/100) := by
  have i := sub_nonneg.mpr a
  have j := sub_nonneg.mpr b
  have poly : testGap x (35/100) =
      8947938041023262149442912/2051322947148200625 * (725/1000-x)^8 +
      66071344031197418098963328/1723111275604488525 * (x-638/1000) * (725/1000-x)^7 +
      9621938014587045197827424/68924451024179541 * (x-638/1000)^2 * (725/1000-x)^6 +
      2115561954220591583682400/7658272336019949 * (x-638/1000)^3 * (725/1000-x)^5 +
      3189442854993028834037500/9846350146311363 * (x-638/1000)^4 * (725/1000-x)^4 +
      15679301233563319374625000/68924451024179541 * (x-638/1000)^5 * (725/1000-x)^3 +
      2078176402149935928906250/22974817008059847 * (x-638/1000)^6 * (725/1000-x)^2 +
      1172124581031705488281250/68924451024179541 * (x-638/1000)^7 * (725/1000-x) +
      408953967030359130859375/551395608193436328 * (x-638/1000)^8 := by
    unfold testGap gain expected
    ring
  rw [poly]
  positivity

private lemma upper (x : ℝ) (a : 725/1000 ≤ x) (b : x ≤ 3/4) :
    0 ≤ testGap x (46/100) := by
  have i := sub_nonneg.mpr a
  have j := sub_nonneg.mpr b
  have poly : testGap x (46/100) =
      788783022670021/147000 * (3/4-x)^8 +
      3152654237422906/55125 * (x-725/1000) * (3/4-x)^7 +
      64396887195441698/275625 * (x-725/1000)^2 * (3/4-x)^6 +
      138099005657605208/275625 * (x-725/1000)^3 * (3/4-x)^5 +
      24675562353023996/39375 * (x-725/1000)^4 * (3/4-x)^4 +
      25794238826899552/55125 * (x-725/1000)^5 * (3/4-x)^3 +
      2207771964409376/11025 * (x-725/1000)^6 * (3/4-x)^2 +
      31375742992768/735 * (x-725/1000)^7 * (3/4-x) +
      60973992928/21 * (x-725/1000)^8 := by
    unfold testGap gain expected
    ring
  rw [poly]
  positivity

public lemma cut {x : ℝ} (a : 638/1000 ≤ x) (b : x ≤ 3/4) :
    ∃ k ∈ Icc (35/100:ℝ) (46/100), x^2-k ∈ Icc (0:ℝ) (18/100) ∧
       1442/1000*(42/100)*(gain x + (x^2-k)) ≤ gain x*expected x k := by
  rcases le_total x (725/1000) with t|t
  · refine ⟨35/100,by norm_num,⟨by nlinarith,by nlinarith⟩,sub_nonneg.mp (lower _ a t)⟩
  · refine ⟨46/100,by norm_num,⟨by nlinarith,by nlinarith⟩,sub_nonneg.mp (upper _ t b)⟩

private lemma amplification {x k r : ℝ} (b : x ≤ 3/4) (k0 : 35/100 ≤ k)
    (l : 42/100 ≤ r) (u : r ≤ 442/1000) :
    (1-x)*k/r^2 + 2*(r-42/100) ≤ (1-x)*k/(42/100)^2 := by
  have t : (1/4)*(35/100) ≤ (1-x)*k :=
    mul_le_mul (by linarith) k0 (by norm_num) (by linarith)
  have s : 0 < r := by linarith
  have m : 0 ≤ (1-x)*k*(r+42/100) - 2*r^2*(42/100)^2 := by
    linarith [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ r+42/100),
      pow_le_pow_left₀ s.le u 2]
  have g := mul_nonneg m (sub_nonneg.mpr l)
  field_simp
  linarith

public lemma pass_test {x k r D M : ℝ} (b : x ≤ 3/4) (a : 638/1000 ≤ x)
    (l : 42/100 ≤ r) (u : r ≤ 442/1000) (k0 : 35/100 ≤ k)
    (w : x^2-k ∈ Icc (0:ℝ) (18/100))
    (q : 1442/1000*(42/100)*(gain x + (x^2-k)) ≤ gain x*expected x k)
    (g : M * gain x ≤ D)
    (v : 1+r-(1-x)*k/r^2-41/100*(x^2-k)^2 ≤ D + M*(x^2-k)) :
    1442/1000*r ≤ D := by
  have z : 39/100 ≤ gain x := by
    unfold gain
    have h : 7/16 ≤ 1-x^2 := by nlinarith
    nlinarith [sq_nonneg x]
  have e : expected x k + 3*(r-42/100) ≤ D + M*(x^2-k) := by
    unfold expected
    linarith [amplification b k0 l u]
  have t : 1442/1000*(gain x + (x^2-k)) ≤ 3*gain x := by linarith [w.2]
  apply (mul_le_mul_iff_left₀ (show 0 < gain x + (x^2-k) by linarith [w.1])).mp
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ gain x by linarith),
    mul_le_mul_of_nonneg_right t (sub_nonneg.mpr l),mul_le_mul_of_nonneg_right g w.1]

end Shape

end
end MandelbrotArea.Periods.Doubling
