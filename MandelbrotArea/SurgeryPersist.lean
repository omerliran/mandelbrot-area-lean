module

public import MandelbrotArea.SurgeryRestriction
public import MandelbrotArea.AutomaticLevels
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
# An actual fixed source of polynomial-like restrictions persists on a parameter ball
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Perturb

variable {W D A' : Set ℂ} {q : ℕ}


/-- A smaller *fixed* source contains the original little filled set.
All sufficiently nearby polynomials map this same source properly with
degree two onto targets containing the closure of the old source. -/
public theorem persists (a : Level c q U W) :
    ∃ A : Set ℂ, IsOpen A ∧ filled ((quad c)^[q]) U ⊆ A ∧ closure A ⊆ U ∧
      ∀ᶠ x in 𝓝 c, ∃ D, closure U ⊆ D ∧ QuadraticLike ((quad x)^[q]) A D := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  obtain ⟨φ,ψ,h⟩ := a.restriction.charts
  obtain ⟨r,p,d,b,t⟩ := trim_radius a h
  have v : r^2 < 1 := pow_lt_one₀ p.le d (by decide)
  have y : closedBall (0:ℂ) r ⊆ Renorm.disk := closedBall_subset_ball d
  refine ⟨_,h.source.openImage _ isOpen_ball (ball_subset_ball d.le),b,?_,?_⟩
  · apply (closure_image (h.source.analytic.continuousOn.mono y)).trans
    exact image_subset_iff.mpr (fun _ m ↦ h.source.bij.mapsTo (y m))
  filter_upwards [injective h v le_rfl,target a h (sq_pos_of_pos p) v t] with x i k
  exact ⟨_,k,restriction h.source h.center p d
    ((analytic h n x).mono (closedBall_subset_ball v)) i k (iterate_entire _ _)
    (fun z m ↦ source_formula h x (y m))⟩

/-- A uniform dynamical and parameter tolerance for this actual
polynomial-like family. -/
public theorem family (a : Level c q U W) :
    ∃ (A : Set ℂ) (η : ℝ), 0 < η ∧ closure A ⊆ U ∧
      thickening η (filled ((quad c)^[q]) U) ⊆ A ∧
      ∀ x ∈ ball c η, ∃ D, closure U ⊆ D ∧ QuadraticLike ((quad x)^[q]) A D := by
  obtain ⟨A,o,k,l,t⟩ := persists a
  obtain ⟨δ,d,y⟩ := a.restriction.compact.exists_thickening_subset_open o k
  obtain ⟨ε,p,h⟩ := Metric.mem_nhds_iff.mp t
  refine ⟨A,min δ ε,lt_min d p,l,?_,fun _ m ↦ h (ball_subset_ball (min_le_right _ _) m)⟩
  intro x m
  obtain ⟨z,v,t⟩ := mem_thickening_iff.mp m
  exact y (mem_thickening_iff.mpr ⟨_,v,t.trans_le (min_le_left _ _)⟩)

end Perturb

end
end MandelbrotArea.Periods.Surgery
