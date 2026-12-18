module

public import MandelbrotArea.RescaleWeightedRecord
public import MandelbrotArea.RescaleCubicInjective
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# The cubic derivative bound along a path near a weighted record
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

variable {P Q W X Y C : ℝ}

public lemma scaled_max (j : 0 < P) (l : 0 ≤ b) (e : 0 ≤ Y)
    (k : 1 ≤ K) (t : 0 < C) (v : b ≤ C*P)
    (u : Q ≤ P + Y + 8*K*X) (x : X ≤ b) :
    b * max P Q ≤ P*(1+C*(1+8*K))*(b+Y) := by
  have y := one_pos.trans_le k
  have z : max P Q ≤ P+Y+8*K*b := max_le (by linarith only [e,mul_nonneg y.le l])
    (by linarith only [u,mul_le_mul_of_nonneg_left x y.le])
  linarith only [mul_le_mul_of_nonneg_left z l,mul_le_mul_of_nonneg_right v e,
    mul_le_mul_of_nonneg_right v (mul_nonneg y.le l),
    mul_nonneg j.le e,mul_nonneg (mul_nonneg j.le t.le) l,
    show 0 ≤ P*C*K*Y by positivity]

public lemma cubic_cost (j : 0 < P) (l : 0 < b) (e : 0 ≤ Y) (q : 0 ≤ X)
    (k : 1 ≤ K) (t : 0 < C) (v : b ≤ C*P) (p : 1 ≤ A) (o : 0 < σ)
    (u : Q ≤ P + Y + 8*K*X)
    (a : σ * (P^3*b) ≤ 64*A * (max P Q)^3 * X)
    (r : 1 ≤ W) (g : 64*A*(1+C*(1+8*K))^3 ≤ σ*W) :
    b^4 ≤ W*X*(b+Y)^3 := by
  rcases le_total b X with w|w
  · have h : b ≤ W*X := w.trans (le_mul_of_one_le_left q r)
    rw [show b^4 = b*b^3 by ring]
    exact mul_le_mul h (pow_le_pow_left₀ l.le (le_add_of_nonneg_right e) 3)
      (by positivity) (by positivity)
  have h := pow_le_pow_left₀ (mul_nonneg l.le (j.le.trans (le_max_left P Q)))
    (scaled_max j l.le e k t v u w) 3
  apply le_of_mul_le_mul_left _ (show 0 < σ*P^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_right a (pow_pos l 3).le,
    mul_le_mul_of_nonneg_right h (mul_nonneg (zero_le_one.trans p) q),
    mul_le_mul_of_nonneg_right g (show 0 ≤ P^3*X*(b+Y)^3 by positivity)]

public theorem weighted_floor (s : NoShort c (n+1)) (e : 0 < η) (a : η ≤ K) (k : 1 ≤ K)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c n (ι*d))
    (u : z ∈ Tube c {y | Earlier c n y} K η d)
    (v : 0 < σ) (w : σ ≤ 1) (y : 2*σ*K ≤ cut K η ι)
    (p : 1 ≤ A) (h : WeightedLow c A (n+1))
    (r : 1 ≤ T*η) (g : 64*A*(1+(4/ι)*(1+8*K))^3 ≤ σ*(T*η)) :
    CubicFloor (deviation c n) z (η*d) (d*‖dyn c n‖) T := by
  obtain ⟨m,i,W,Y⟩ := along s e a k l o b u v w y
  have j := norm_pos_iff.mpr (s.weaken (Nat.le_succ n)).nonzero
  have J : 0 < ‖critical n c‖ := by
    rw [critical_eq]
    exact norm_pos_iff.mpr (b.avoids n le_rfl _ (mem_ball_self b.pos))
  have t : ‖(quad c)^[n] z‖ ≤ ‖critical n c‖ + ‖deviation c n z‖ :=
    sub_le_iff_le_add'.mp (norm_sub_norm_le _ _)
  have B : d*‖dyn c n‖ ≤ 4/ι*‖critical n c‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ o]
    linarith only [b.slope le_rfl]
  rw [CubicFloor,slope_eq,← mul_assoc T η d,mul_assoc (T*η) d]
  have X := mul_nonneg l.le (norm_nonneg (deriv ((quad c)^[n]) z))
  refine cubic_cost (Q:=‖critical m c‖) J (mul_pos l j) (norm_nonneg (deviation c n z))
    X k (by positivity) B p v (by linarith only [t,Y]) ?_ r g
  have M : 0 < max ‖critical n c‖ ‖critical m c‖ := J.trans_le (le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_right (h.product i p) (mul_pos v l).le,
    mul_le_mul_of_nonneg_right W (show 0 ≤ A*d*(max ‖critical n c‖ ‖critical m c‖)^3 by positivity)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
