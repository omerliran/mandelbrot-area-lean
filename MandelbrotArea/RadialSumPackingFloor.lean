module

public import MandelbrotArea.RadialSumPackingState
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# A lower distance bound at the exponential multiplier scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

namespace State

variable (A : State m h W c p)
include A

public lemma rotate {Z : ℕ → ℂ → Prop}
    (a : ∀ e ∈ row m h, Z e.1 (W e.2)) {e} (t : e ∈ row m h) :
    Z e.1 (W (e.2+1)) := by
  obtain ⟨u,b⟩ := row_mem.mp t
  rcases (show e.2+1 ≤ h from b).eq_or_lt with d|d
  · rw [d,A.last]
    exact a (e.1,0) (row_mem.mpr ⟨u,A.pos⟩)
  exact a (e.1,e.2+1) (row_mem.mpr ⟨u,d⟩)

public lemma base (N : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ e ∈ row m h,
    1 ≤ B*(‖mulAt c p m‖^2)^N * dist (X c m W N e.1 e.2) p := by
  apply Eventually.exists (f:=atTop)
  apply (eventually_ge_atTop (1:ℝ)).and
  apply (eventually_all_finset _).mpr
  intro e _
  have l := A.scale_pos
  have q := A.dist_pos N e.1 e.2
  simp only [mul_assoc,← div_le_iff₀ (by positivity : 0 <
    (‖mulAt c p m‖^2)^N * dist (X c m W N e.1 e.2) p)]
  exact eventually_ge_atTop _

public theorem distance_floor :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop, ∀ e ∈ row m h,
      1 ≤ B*(‖mulAt c p m‖^2)^n * dist (X c m W n e.1 e.2) p := by
  obtain ⟨N,b⟩ := eventually_atTop.1 A.bounds
  obtain ⟨B,r,t⟩ := A.base N
  refine ⟨B,r,eventually_atTop.2 ⟨N,?_⟩⟩
  intro n d
  induction n, d using Nat.le_induction with
  | base => exact t
  | succ n d ih =>
    intro e l
    have u := A.rotate (Z:=fun i z ↦
      1 ≤ B*(‖mulAt c p m‖^2)^n * dist (path c z (ratio^index m n i)) p) ih l
    change 1 ≤ B*(‖mulAt c p m‖^2)^n * dist (X c m W n e.1 (e.2+1)) p at u
    rw [dynamics_dist A.mem A.toAngles A.fixed] at u
    rw [pow_succ,← mul_assoc B,mul_assoc _ (‖mulAt c p m‖^2)]
    have k := zero_lt_one.trans_le r
    exact u.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (((b n d).2 e l).2) dist_nonneg) (by positivity))

end State

end Packing

end
end MandelbrotArea.Periods.Renorm
