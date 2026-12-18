module

public import MandelbrotArea.SurgeryApproachChart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Coverage with exponentially deteriorating relative multiplier depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

/-- A point of the actual component, at most half the distance from
the parameter to the center, with a relative radial cost. -/
public structure Encounter (c : ℂ) (G : ↑components) (K : ℝ) : Prop where
  witness : ∃ z : ℂ, ‖z‖ < 1 ∧
    2*dist (Dirichlet.g G z) c ≤ dist c (central G).val ∧
    8*dist (Dirichlet.g G z) c ≤ Real.exp K * ((1-‖z‖)^2 * dist c (central G).val)

public theorem Encounter.density_le (s : c ∉ attracting) (u : Encounter c G K) :
    density c G ≤ 2*K := by
  obtain ⟨z,v,k,h⟩ := u.witness
  have p := mul_pos (sq_pos_of_pos (sub_pos.mpr v)) (center_dist_pos s G)
  have y := (half s G v k).trans h
  rw [mul_comm (Real.exp K)] at y
  have q := Real.exp_le_exp.mp (le_of_mul_le_mul_left y p)
  linarith only [q]

public theorem period_area (s : c ∉ attracting) (u : Encounter c G K) :
    dist c (central G).val ^ 2 * π ≤ 2*K * volume.real G.val :=
  density_le.mp (u.density_le s)

public theorem coverage (s : c ∉ attracting) (b : 0 < K)
    (v : ∀ᶠ n : ℕ in atTop, ∃ I : Finset (↑components), I.card = n ∧
      ∀ G ∈ I, Encounter c G (K*n)) : Ample c := by
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [v] with n h
  obtain ⟨I,t,w⟩ := h
  refine ⟨I,t,fun G j ↦ ?_⟩
  rw [mul_assoc (2:ℝ) K]
  exact period_area s (w G j)

public theorem successive (s : c ∉ attracting) (b : 0 < K) {U : ℕ → ↑components}
    (v : Injective U) (h : ∀ j, Encounter c (U j) (K*((j:ℝ)+1))) : Ample c := by
  apply coverage s b
  filter_upwards with n
  refine ⟨(Finset.range n).image U,by rw [Finset.card_image_of_injective _ v,
    Finset.card_range],?_⟩
  intro V a
  obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp a
  have y : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp m
  obtain ⟨z,p,l,t⟩ := (h j).witness
  exact ⟨z,p,l,t.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left y b.le)) (by positivity))⟩

end Approach

end
end MandelbrotArea.Periods.Surgery
