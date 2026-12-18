module

public import MandelbrotArea.RescaleTranslateFloor
public import MandelbrotArea.RescaleCompare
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
# A lower derivative bound on a tube at a shifted record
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

public lemma product_record (h : Low c A (n+1)) (i : m ≤ n) (p : 1 ≤ A)
    (v : 0 < σ) (l : 0 < d)
    (w : σ * ‖dyn c m‖ ≤ 64*‖deriv ((quad c)^[n]) z‖)
    (y : ‖critical m c‖ ≤ ‖(quad c)^[n] z‖ + 8*K*d*‖deriv ((quad c)^[n]) z‖) :
    σ * ‖critical n c‖ * (d * ‖dyn c n‖) ≤
      64*A*(d*‖deriv ((quad c)^[n]) z‖)*(‖(quad c)^[n] z‖+8*K*(d*‖deriv ((quad c)^[n]) z‖)) := by
  have t := h (m+1) (by omega)
  rw [critical_step c n,critical_step c m] at t
  have a := one_pos.trans_le p
  linarith only [mul_le_mul_of_nonneg_left t (mul_pos v l).le,
    mul_le_mul_of_nonneg_right w (show 0 ≤ A*d*‖critical m c‖ by positivity),
    mul_le_mul_of_nonneg_left y (show 0 ≤ A*d*‖deriv ((quad c)^[n]) z‖ by positivity)]

public lemma tube_floor (s : NoShort c (n+1)) (e : 0 < η) (a : η ≤ K) (k : 1 ≤ K)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c n (ι*d))
    (u : z ∈ Tube c {y | Earlier c n y} K η d)
    (v : 0 < σ) (w : σ ≤ 1) (y : 2*σ*K ≤ cut K η ι)
    (p : 1 ≤ A) (h : Low c A (n+1)) (q : ι ≤ 1)
    (r : 1 ≤ T*η) (g : 64*A*(1+8*K) ≤ σ*(ι/4)*(T*η)) :
    Floor (deviation c n) z (η*d) (d*‖dyn c n‖) T := by
  obtain ⟨m,i,W,Y⟩ := along s e a k l o b u v w y
  have j := norm_pos_iff.mpr (s.weaken (Nat.le_succ n)).nonzero
  have J : 0 < ‖critical n c‖ := by
    rw [critical_eq]
    exact norm_pos_iff.mpr (b.avoids n le_rfl _ (mem_ball_self b.pos))
  have t : ‖(quad c)^[n] z‖ ≤ ‖critical n c‖ + ‖deviation c n z‖ :=
    sub_le_iff_le_add'.mp (norm_sub_norm_le _ _)
  have D : ι/4*(d*‖dyn c n‖) ≤ ‖critical n c‖ := by linarith only [b.slope le_rfl]
  have f := translate_arith J (mul_nonneg l.le (norm_nonneg _)) (norm_nonneg _)
    (mul_pos l j) k p (by positivity) (by linarith only [q]) D t v
    (product_record h i p v l W Y) r g
  rw [Floor,slope_eq]
  exact f.trans_eq (by ring)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
