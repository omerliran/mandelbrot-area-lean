module

public import MandelbrotArea.RescaleMovingBlock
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
# A derivative comparison throughout the tube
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

public lemma slope_pos (e : 0 < η) (l : 0 < d)
    (u : z ∈ Tube c {y | Earlier c n y} K η d) :
    0 < ‖deriv ((quad c)^[n]) z‖ := by
  rw [(state c z n).2.deriv]
  apply norm_pos_iff.mpr
  apply Punctures.unramified
  intro i v j
  exact (mul_pos e l).not_ge (by simpa using u.2 z ⟨i,v,j⟩)

/-- At every point of the tube, some derivative on the critical
orbit is no larger up to a uniform factor. The corresponding value
is close at the scale of the derivative at the moving point. -/
public lemma along (s : NoShort c (n+1)) (e : 0 < η) (a : η ≤ K) (k : 1 ≤ K)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c n (ι*d))
    (u : z ∈ Tube c {y | Earlier c n y} K η d)
    (v : 0 < σ) (w : σ ≤ 1) (y : 2*σ*K ≤ cut K η ι) :
    ∃ m ≤ n, σ * ‖dyn c m‖ ≤ 64*‖deriv ((quad c)^[n]) z‖ ∧
      ‖critical m c‖ ≤ ‖(quad c)^[n] z‖ + 8*K*d*‖deriv ((quad c)^[n]) z‖ := by
  by_cases h : z = c
  · subst z
    refine ⟨n,le_rfl,?_,?_⟩
    · rw [(state c c n).2.deriv]
      change σ*‖dyn c n‖ ≤ 64*‖dyn c n‖
      exact mul_le_mul_of_nonneg_right (by linarith only [w]) (norm_nonneg _)
    rw [critical_eq]
    exact le_add_of_nonneg_right (by positivity)
  have j := dist_pos.mpr h
  have t := slope_pos e l u
  let r := 8*dist z c*‖deriv ((quad c)^[n]) z‖
  have P : 0 < r := by unfold r;positivity
  obtain ⟨m,X,g,U,Y,V⟩ := moving_block (x:=z) (c:=c) (n:=n) P le_rfl (by
    rw [Nat.sub_self,iterate_zero_apply]
    unfold r
    linarith only [mul_pos j t])
  have Z : 2*(σ*dist z c) ≤ cut K η ι * d := by
    linarith only [mul_le_mul_of_nonneg_right y l.le,mul_le_mul_of_nonneg_left u.1 v.le]
  have J := Z.trans (mul_le_mul_of_nonneg_right (cut_le e a o) l.le)
  have E : σ*dist z c ≤ dist (g 0) c := by
    rw [Y]
    rcases X.eq_or_lt with rfl|X
    · rw [Nat.sub_self,iterate_zero_apply]
      exact mul_le_of_le_one_left j.le w
    exact (show σ*dist z c ≤ cut K η ι*d by linarith only [Z,mul_pos v j]).trans
      (tube_orbit s e a l o b u (by omega) (by omega))
  obtain ⟨Q,F⟩ := crossing U V (mul_pos v j) ((b.injective X).mono (ball_subset_ball J)) E
  refine ⟨m,X,?_,?_⟩
  · apply le_of_mul_le_mul_left _ j
    unfold r at F
    linarith only [F]
  rw [dist_eq_norm] at Q
  unfold r at Q
  linarith only [Q,norm_sub_norm_le (critical m c) ((quad c)^[n] z),
    mul_le_mul_of_nonneg_right u.1 t.le]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
