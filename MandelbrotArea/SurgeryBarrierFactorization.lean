module

public import MandelbrotArea.SurgeryBarrierLinear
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
# An explicit form of the radial projection bound on a polynomial level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

/-- All zeros outside S have price one. Arbitrary multiplicities are
accepted, with one factor per repetition. -/
public theorem LevelSet.product {ι : Type*} (h : LevelSet S F B)
    (p : c ∈ S) (d : F c ≠ 0) (I : Finset ι) (a : ι → ℂ) (m : ι → ℕ)
    (z : ∀ i ∈ I, F (a i) = 0)
    (y : ∀ x, F x = (∏ i ∈ I, ((x-a i)/(c-a i))^(m i)) * F c) :
    B ≤ (∏ i ∈ I, price (radius S (a i)/dist c (a i))^(m i)) * ‖F c‖ := by
  by_contra! t
  obtain ⟨b,v,l⟩ := exists_between (max_lt (h.strict _ p) t)
  obtain ⟨k,w⟩ := max_lt_iff.mp v
  have u := (norm_nonneg _).trans_lt k
  have g (i) (j : i ∈ I) : 0 < dist c (a i) := by
    apply dist_pos.mpr
    rintro rfl
    exact d (z i j)
  have f := Bound.prod (I:=I) (F:=fun i x ↦ ((x-a i)/(c-a i))^(m i))
    (K:=fun i ↦ price (radius S (a i)/dist c (a i))^(m i))
    (fun i j ↦ (h.factor u l (z i j) (g i j)).pow _)
  have h₀ := f.mul (original (f:=fun _ ↦ F c) (fun _ _ ↦ analyticAt_const) (fun _ _ ↦ d))
  have r := (reduce h.toRegion h.entire u l).1
  exact w.not_ge (h₀.minimum r.bounded (subset_closure ⟨p,k⟩) u
    (fun x j ↦ ((r.edge _ j).symm.trans (congrArg norm (y x))).le))

end Barrier

end
end MandelbrotArea.Periods.Surgery
