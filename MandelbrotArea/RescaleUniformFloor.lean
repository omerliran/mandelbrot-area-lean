module

public import MandelbrotArea.RescaleTubeFloor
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
# Uniform constants for paths of bounded thickness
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

public theorem uniform_floor (k : 1 ≤ K) (e : 0 < η) (a : η ≤ 1)
    (o : 0 < ι) (q : ι ≤ 1) (p : 1 ≤ A) :
    ∃ T : ℝ, Real.exp 10 ≤ T ∧
      ∀ {c z : ℂ} {n : ℕ} {d : ℝ}, NoShort c (n+1) → 0 < d → ClearDisk c n (ι*d) →
        Low c A (n+1) → z ∈ Tube c {y | Earlier c n y} K η d →
        Floor (deviation c n) z (η*d) (d*‖dyn c n‖) T := by
  have h := a.trans k
  have l := one_pos.trans_le k
  let σ := min 1 (cut K η ι/(2*K))
  have v : 0 < σ := lt_min one_pos (div_pos (cut_pos e h o) (by positivity))
  have y : 2*σ*K ≤ cut K η ι := by
    rw [mul_assoc,mul_left_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let F := 64*A*(1+8*K)/(σ*(ι/4))
  let T := max (Real.exp 10) (max 1 F / η)
  have m : max 1 F ≤ T*η :=
    (div_le_iff₀ e).mp (le_max_right _ _)
  refine ⟨T,le_max_left _ _,?_⟩
  intro c z n d s t b j u
  exact tube_floor s e h k t o b u v (min_le_left _ _) y p j q
    ((le_max_left _ _).trans m) ((div_le_iff₀' (by positivity)).mp ((le_max_right _ F).trans m))

public lemma expand_tube (b : 0 < d) (a : η ≤ 1) (u : z ∈ Tube c U K η d)
    (h : x ∈ closedBall z (η/2*d)) : x ∈ Tube c U (K+1) (η/2) d := by
  constructor
  · linarith only [mem_closedBall.mp h,u.1,dist_triangle x z c,
      mul_le_mul_of_nonneg_right a b.le,b]
  intro y t
  linarith only [mem_closedBall.mp h,u.2 y t,dist_triangle_left z y x]

public lemma initial (b : 0 < d) (l : η ≤ 1) (h : 1 ≤ T) :
    Control (deviation c n) c (η*d) (d*‖dyn c n‖) T := by
  constructor
  · rw [deviation,← critical_eq,sub_self,norm_zero]
    positivity
  rw [slope_eq,(state c c n).2.deriv]
  change _ * ‖dyn c n‖ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (l.trans h) (by positivity)

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
