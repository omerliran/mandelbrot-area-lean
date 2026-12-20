module

public import MandelbrotArea.SurgeryRootFloorTerminalTotal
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Selecting a visit by its weighted distance
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- Choose a point separated from all earlier visits by an amount
proportional to its own weight. The full cost is paid only once. -/
public lemma weighted_separation (d W : ℕ → ℝ) (p : ∀ i ∈ I, 0 ≤ W i)
    (y : n ∈ I) (e : d n = 0) :
    ∃ l ∈ I, d l + W l ≤ ∑ i ∈ I, W i ∧
      ∀ j ∈ I, j < l → d l + W l ≤ d j := by
  let S (k : ℕ) := I.filter (fun j ↦ j ≤ k)
  obtain ⟨l,b,g⟩ := I.exists_min_image (fun k ↦ d k + ∑ i ∈ S k, W i) ⟨n,y⟩
  have u (k) : S k ⊆ I := Finset.filter_subset ..
  have v : l ∈ S l := Finset.mem_filter.mpr ⟨b,le_rfl⟩
  have m : W l ≤ ∑ i ∈ S l, W i :=
    Finset.single_le_sum (f:=W) (fun i h ↦ p i (u _ h)) v
  have z := g n y
  rw [e,zero_add] at z
  refine ⟨l,b,(add_le_add_right m _).trans (z.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (u n) (fun i h _ ↦ p i h))),?_⟩
  intro j w t
  have h : insert l (S j) ⊆ S l := by
    apply Finset.insert_subset v
    intro i X
    obtain ⟨r,q⟩ := Finset.mem_filter.mp X
    exact Finset.mem_filter.mpr ⟨r,q.trans t.le⟩
  have E := Finset.sum_le_sum_of_subset_of_nonneg (f:=W) h (fun i k _ ↦ p i (u _ k))
  rw [Finset.sum_insert (show l ∉ S j from fun q ↦ t.not_ge (Finset.mem_filter.mp q).2)] at E
  linarith only [g j w,E]

end
end MandelbrotArea.Periods.Surgery.RootFloor
