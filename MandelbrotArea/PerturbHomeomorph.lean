module

public import MandelbrotArea.PerturbGraph
public import MandelbrotArea.Centers
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The boundary correspondence as a homeomorphism
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Atlas
variable (A : Atlas T)

public lemma projection (l : ‖e‖ < 1) {f : ℂ × ℂ → ℂ} (a : Continuous f) :
    f '' A.graph e = closure (range fun i ↦ f (A.loc i 0,A.loc i e)) := by
  have t : f '' A.pairs e = range (fun i ↦ f (A.loc i 0,A.loc i e)) := by
    rw [pairs,← range_comp]
    rfl
  rw [← t]
  exact Subset.antisymm (image_closure_subset_closure_image a)
    (closure_minimal (image_mono subset_closure) ((A.compact_graph l).image a).isClosed)

public lemma source_eq (l : ‖e‖ < 1) : Prod.fst '' A.graph e = closure attracting := by
  rw [A.projection l continuous_fst,A.starts]

public lemma target_eq (l : ‖e‖ < 1) : Prod.snd '' A.graph e = closure (A.target e) := by
  rw [A.projection l continuous_snd,A.loc_range,target]

public lemma from_source (l : ‖e‖ < 1) (p : x ∈ closure attracting) :
    ∃ y, (x,y) ∈ A.graph e := by
  rw [← A.source_eq l] at p
  obtain ⟨⟨x,y⟩,h,rfl⟩ := p
  exact ⟨y,h⟩

public lemma from_boundary (l : ‖e‖ < 1) (p : x ∈ frontier M) :
    ∃ y, (x,y) ∈ A.graph e :=
  A.from_source l (boundary_approximated p)

public lemma from_target (l : ‖e‖ < 1) (p : y ∈ closure (A.target e)) :
    ∃ x, (x,y) ∈ A.graph e := by
  rw [← A.target_eq l] at p
  obtain ⟨⟨x,y⟩,h,rfl⟩ := p
  exact ⟨x,h⟩

@[expose] public def transport (l : ‖e‖ < 1) : closure attracting ≃ₜ closure (A.target e) := by
  letI := isCompact_iff_compactSpace.mp (A.compact_graph l)
  have q : BijOn Prod.fst (A.graph e) (closure attracting) := by
    rw [← A.source_eq l]
    exact ⟨mapsTo_image _ _,A.inject_first l,surjOn_image _ _⟩
  have p : BijOn Prod.snd (A.graph e) (closure (A.target e)) := by
    rw [← A.target_eq l]
    exact ⟨mapsTo_image _ _,A.inject_second l,surjOn_image _ _⟩
  let X := Continuous.homeoOfEquivCompactToT2 (f:=q.equiv _)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  let Y := Continuous.homeoOfEquivCompactToT2 (f:=p.equiv _)
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact X.symm.trans Y

public lemma transport_spec (l : ‖e‖ < 1) (x : closure attracting) :
    (x.val,(A.transport l x).val) ∈ A.graph e := by
  obtain ⟨y,p⟩ := A.from_source l x.property
  let b : A.graph e := ⟨(x.val,y),p⟩
  have r : (A.transport l x).val = y := by
    unfold transport
    dsimp only
    exact congrArg (fun u : A.graph e ↦ u.val.2) (Equiv.symm_apply_apply _ b)
  rwa [r]

end Atlas

end
end MandelbrotArea.Periods.Perturbation
