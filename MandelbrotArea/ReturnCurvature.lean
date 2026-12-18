module

public import MandelbrotArea.ReturnTangent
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
# Bounded parameter curvature

In the recurrence for the second parameter derivative the two old
second derivatives contribute at most 1+2Y in total, where
Y = p m(p²). This gives a contraction after normalization even
if the two terms have opposite signs.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

public structure Controlled (j : ℕ) (t : ℝ) extends Tangent j t where
  second : ∀ u ∈ segment j t, p j t * |k j t u| ≤ 128 * H j t ^ 2

namespace Controlled

private lemma contraction {x Y : ℝ} (l : x ∈ Icc (0:ℝ) (42/100))
    (b : 39/50*(1+x) ≤ Y) :
    x*((2*Y+1)*128+16) ≤ 128*(2*Y-1)^2 := by
  have f : 0 ≤ (Y-39/50*(1+x))*(4*(Y+39/50*(1+x))-4-2*x) :=
    mul_nonneg (sub_nonneg.mpr b) (by linarith [l.1])
  linarith [l.2,sq_nonneg (42/100-x)]

private lemma estimate {p H k g y m l h u Y : ℝ} (pp : 0 < p) (hp : 0 < H)
    (b : p*|k| ≤ 128*H^2) (c : p*|g| ≤ 128*H^2) (a : 0 < y) (s : 0 < m)
    (v : 0 ≤ l) (w : p*l ≤ 2*H*m) (i : 0 < h) (d : h ≤ H)
    (q : 0 ≤ u) (r : u ≤ m) (t : y*m ≤ Y) (e : Y ≤ 142/100) (z : p*m ≤ 183/100) :
    p*|2*y*m*k-g + 4*y*l*h + 2*u*h^2| ≤ ((2*Y+1)*128+16)*H^2 := by
  have x : p*|2*y*m*k| ≤ 2*Y*128*H^2 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*y*m by positivity)]
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*y*m by positivity),
      mul_le_mul_of_nonneg_right t (sq_nonneg H)]
  have j : p*(4*y*l*h) ≤ 8*Y*H^2 := by
    have j1 := mul_le_mul_of_nonneg_left d (show 0 ≤ p*y*l by positivity)
    have j2 := mul_le_mul_of_nonneg_right w (show 0 ≤ y*H by positivity)
    linarith [mul_le_mul_of_nonneg_right t (sq_nonneg H)]
  have f : p*(2*u*h^2) ≤ 2*(183/100)*H^2 := by
    have f1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i.le d 2)
      (show 0 ≤ p*u by positivity)
    linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left r pp.le).trans z) (sq_nonneg H)]
  have o := abs_add_le (2*y*m*k-g+4*y*l*h) (2*u*h^2)
  have o' := abs_add_le (2*y*m*k-g) (4*y*l*h)
  rw [abs_of_nonneg (show 0 ≤ 2*u*h^2 by positivity)] at o
  rw [abs_of_nonneg (show 0 ≤ 4*y*l*h by positivity)] at o'
  have m1 := mul_le_mul_of_nonneg_left (abs_sub _ _ : |2*y*m*k-g| ≤ _) pp.le
  linarith [mul_le_mul_of_nonneg_left o pp.le,mul_le_mul_of_nonneg_left o' pp.le,
    mul_le_mul_of_nonneg_right e (sq_nonneg H),sq_nonneg H]

variable {j : ℕ} {t u : ℝ} (d : Controlled j t) (r : Ratio j t)
include d r

public lemma second_next (a : u ∈ segment (j+1) t) :
    p j t*|k (j+1) t u| ≤ ((2*(p j t*m j t (p j t^2))+1)*128+16)*H j t^2 := by
  have b := d.sub r a
  have v := d.lands r a
  have g := d.slope _ v
  have c : p j t*m j t (G j t u^2) ≤ 183/100 :=
    (mul_le_mul_of_nonneg_left (d.m_anti start v v.1) d.pos.le).trans (d.m0 r).2
  rw [k]
  exact estimate d.pos d.speed (d.second _ b) (d.second _ v) (d.inside r a)
    g (d.mixed _ v) (d.small _ v) (d.h_inner r a) (d.h_le b) (d.bend v)
    (sub_le_self _ (mul_nonneg (by positivity) (d.convex _ v))) (d.outer r a)
    (by linarith [d.endpoints.2.2.2,(d.fraction r).2]) c

public lemma speed_sq : (2*(p j t*m j t (p j t^2))-1)^2 * H j t^2 ≤ H (j+1) t ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by linarith [d.endpoints.2.2.1,(d.fraction r).1])
    d.speed.le) d.speed_lower _

public theorem double (a : 0 < p (j+1) t) : Controlled (j+1) t := by
  refine ⟨d.toTangent.double r a,?_⟩
  intro u hu
  have x := mul_le_mul_of_nonneg_left (d.second_next r hu) (d.fraction r).1
  have q := mul_le_mul_of_nonneg_right (contraction (d.fraction r) d.endpoints.2.2.1)
    (sq_nonneg (H j t))
  rw [← d.ratio_eq]
  linarith [d.speed_sq r]

public theorem curvature : p j t * |k (j+1) t 0| ≤ 2000 * H (j+1) t ^ 2 := by
  have a : (2*(p j t*m j t (p j t^2))+1)*128+16 ≤ 510 :=
    by linarith [d.endpoints.2.2.2,(d.fraction r).2]
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num) d.speed.le) (d.forward r.nn) 2
  linarith [d.second_next r start,mul_le_mul_of_nonneg_right a (sq_nonneg (H j t)),
    sq_nonneg (H j t)]

end Controlled

end
end MandelbrotArea.Periods.Doubling
