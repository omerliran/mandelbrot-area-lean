module

public import MandelbrotArea.PerturbRelative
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
# Conjugacy on the closed critical orbit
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

@[expose] public def orbitSet (A : Atlas T) (x e : ℂ) := closure (range fun i ↦ A.post x i e)
@[expose] public def orbitPairs (A : Atlas T) (x e : ℂ) :=
  range (fun i ↦ ((quad x)^[i] 0,A.post x i e))
@[expose] public def orbitGraph (A : Atlas T) (x e : ℂ) := closure (A.orbitPairs x e)
@[expose] public def orbitClosure (x : ℂ) := closure (range (fun i : ℕ ↦ (quad x)^[i] 0))

public lemma orbit_base (x e : ℂ) (i : ℕ) : ((quad x)^[i] 0,A.post x i e) ∈ A.orbitGraph x e :=
  subset_closure (show _ ∈ A.orbitPairs x e from ⟨i,rfl⟩)

public lemma orbit_compact (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    IsCompact (A.orbitGraph x e) := by
  apply ((isCompact_closedBall (0:ℂ) 4).prod (isCompact_closedBall (0:ℂ) 4)).closure_of_subset
  rintro _ ⟨i,rfl⟩
  exact ⟨mem_closedBall_zero_iff.mpr (by simpa only [A.post_start h i] using A.post_size h i (by norm_num : ‖(0:ℂ)‖ < 1)),
    mem_closedBall_zero_iff.mpr (A.post_size h i l)⟩

public lemma orbit_projection (l : ‖e‖ < 1) (h : x ∈ closure attracting)
    {f : ℂ × ℂ → ℂ} (a : Continuous f) :
    f '' A.orbitGraph x e = closure (range fun i ↦ f ((quad x)^[i] 0,A.post x i e)) := by
  have t : f '' A.orbitPairs x e = range (fun i ↦ f ((quad x)^[i] 0,A.post x i e)) := by
    rw [orbitPairs,← range_comp]
    rfl
  rw [← t]
  exact Subset.antisymm (image_closure_subset_closure_image a)
    (closure_minimal (image_mono subset_closure) ((A.orbit_compact l h).image a).isClosed)

public lemma orbit_distort (l : ‖e‖ < 1) (h : x ∈ closure attracting)
    {a b : ℂ × ℂ} (u : a ∈ A.orbitGraph x e) (v : b ∈ A.orbitGraph x e) :
    scaled e a b := by
  refine closure_minimal ?_ (scaled_closed l a) v
  rintro _ ⟨j,rfl⟩
  apply (scaled_symm _ _ _).mpr
  refine closure_minimal ?_ (scaled_closed l _) u
  rintro _ ⟨i,rfl⟩
  exact A.post_distortion l h j i

@[expose] public def orbitCoordinates (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    (A.orbitGraph x e ≃ₜ orbitClosure x) × (A.orbitGraph x e ≃ₜ A.orbitSet x e) := by
  letI := isCompact_iff_compactSpace.mp (A.orbit_compact l h)
  have q : BijOn Prod.fst (A.orbitGraph x e) (orbitClosure x) := by
    have s : Prod.fst '' A.orbitGraph x e = orbitClosure x := A.orbit_projection l h continuous_fst
    rw [← s]
    exact ⟨mapsTo_image _ _,fun _ p _ t v ↦ Prod.ext v (((A.orbit_distort l h p t).iff l).mp v),
      surjOn_image _ _⟩
  have p : BijOn Prod.snd (A.orbitGraph x e) (A.orbitSet x e) := by
    have s : Prod.snd '' A.orbitGraph x e = A.orbitSet x e := A.orbit_projection l h continuous_snd
    rw [← s]
    exact ⟨mapsTo_image _ _,fun _ p _ t v ↦ Prod.ext (((A.orbit_distort l h p t).iff l).mpr v) v,
      surjOn_image _ _⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=q.equiv _)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _),
    Continuous.homeoOfEquivCompactToT2 (f:=p.equiv _)
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩

public def orbitMotion (l : ‖e‖ < 1) (h : x ∈ closure attracting) :
    orbitClosure x ≃ₜ A.orbitSet x e :=
  (A.orbitCoordinates l h).1.symm.trans (A.orbitCoordinates l h).2

public lemma orbit_spec (l : ‖e‖ < 1) (h : x ∈ closure attracting) (u : orbitClosure x) :
    (u.val,(A.orbitMotion l h u).val) ∈ A.orbitGraph x e := by
  let g := (A.orbitCoordinates l h).1.symm u
  have a : g.val.1 = u.val := congrArg Subtype.val ((A.orbitCoordinates l h).1.apply_symm_apply u)
  have m : (g.val.1,(A.orbitMotion l h u).val) ∈ A.orbitGraph x e := g.property
  rwa [a] at m

end Atlas

end
end MandelbrotArea.Periods.Perturbation
