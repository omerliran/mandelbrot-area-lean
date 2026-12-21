module

public import MandelbrotArea.FaberPullInteriorLimit
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Open images of limiting iterates and double limits of return times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


variable {L : Ultrafilter ℕ}

public theorem interior_image (a : Regular c) (u : AnalyticOnNhd ℂ f (interior (body c)))
    (t : ∀ z ∈ interior (body c),
      Tendsto (fun i ↦ (quad c)^[i] z) (L : Filter ℕ) (𝓝 (f z))) :
    IsOpen (f '' interior (body c)) ∧ f '' interior (body c) ⊆ interior (body c) := by
  have o : IsOpen (f '' interior (body c)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,b,rfl⟩
    rw [← (u x b).hasStrictDerivAt.map_nhds_eq (nonconstant_limit (N:=id) a t b)]
    exact image_mem_map (isOpen_interior.mem_nhds b)
  refine ⟨o,o.subset_interior_iff.mpr ?_⟩
  rintro _ ⟨x,b,rfl⟩
  exact (body_compact a.mem).isClosed.mem_of_tendsto (t x b)
    (Eventually.of_forall fun i ↦ forward (interior_subset b) i)

public lemma tail_limit (L : Ultrafilter ℕ) (c : ℂ) (j : ℕ) :
    ∃ g, AnalyticOnNhd ℂ g (interior (body c)) ∧
      (∀ z ∈ interior (body c), ‖g z‖ ≤ 2) ∧
      ∀ z ∈ interior (body c), Tendsto (fun i ↦ (quad c)^[i-j] z) (L : Filter ℕ)
        (𝓝 (g z)) := by
  obtain ⟨g,a,b,t,_⟩ := family (U:=interior (body c)) (Y:=fun i ↦ (quad c)^[i-j]) L
    isOpen_interior (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ m ↦ interior_subset m _)
  exact ⟨g,a,b,t⟩

public lemma two_limits {G : ℕ → ℂ → ℂ}
    (b : (L : Filter ℕ) ≤ atTop)
    (h : ∀ j, Tendsto (fun i ↦ (quad c)^[i-j] x) (L : Filter ℕ) (𝓝 (G j x)))
    (t : Tendsto (fun j ↦ G j x) (L : Filter ℕ) (𝓝 x)) : Returns c x := by
  intro U d N
  obtain ⟨V,p,o,v⟩ := _root_.mem_nhds_iff.mp d
  obtain ⟨j,m⟩ := (t.eventually (o.mem_nhds v)).exists
  have k : ∀ᶠ i in (L : Filter ℕ), j + N ≤ i := (eventually_ge_atTop _).filter_mono b
  obtain ⟨i,e,r⟩ := (k.and ((h j).eventually (o.mem_nhds m))).exists
  exact ⟨i-j,by omega,p r⟩
end
end MandelbrotArea.Faber.Pull
