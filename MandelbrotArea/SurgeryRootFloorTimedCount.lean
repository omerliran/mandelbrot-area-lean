module

public import MandelbrotArea.SurgeryRootFloorTimedCoverage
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
# A count at growing exit derivatives using only time-weighted tests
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

public lemma timed_half (s : NoShort c n)
    (a : ∀ i < (n+1)/2, timed c i ≤ 36*timed c n →
      (T+2)*‖critical n c‖ < ‖critical i c‖) :
    ∀ j < (n+1)/2, T*‖critical n c‖ < ‖critical j c‖ := by
  intro j e
  obtain ⟨i,h⟩ := Visits.nearest c n (show 0 < (n+1)/2 by omega)
  have b := h.2 j e
  rw [dist_eq_norm,dist_eq_norm] at b
  linarith only [b,a i h.1 (timed_nearest s h le_rfl (by omega)),
    norm_sub_le (critical j c) (critical n c),norm_le_norm_sub_add (critical i c) (critical n c)]

open ExteriorLift.Free

public theorem timed_count :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 1 ≤ Φ t) ∧
    ∀ {c : ℂ} {K : ℝ}, c ∉ attracting → 0 < K →
      (∀ᶠ N : ℕ in atTop, ∃ I : Finset ℕ, I.card = N ∧
        ∀ n ∈ I, 0 < n ∧ ‖dyn c (n+1)‖^2 ≤ K*N ∧
        ∀ j < (n+1)/2, timed c j ≤ 36*timed c n →
          Φ ‖dyn c (n+1)‖*‖critical n c‖ < ‖critical j c‖) →
      Ample c := by
  obtain ⟨Φ,h,u,G⟩ := half_count
  refine ⟨fun x ↦ Φ x+2,fun i j l ↦ add_le_add_left (h l) _,
    fun x ↦ by linarith only [u x],?_⟩
  intro c K s p q
  apply G s p
  filter_upwards [q] with N e
  obtain ⟨I,a,g⟩ := e
  refine ⟨I,a,?_⟩
  intro n l
  obtain ⟨b,d,w⟩ := g n l
  exact ⟨b,d,timed_half (no_short_of_out s n) w⟩

public theorem timed_sequence :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 1 ≤ Φ t) ∧
    ∀ {c : ℂ} {K : ℝ} {n : ℕ → ℕ}, c ∉ attracting → 0 < K →
      Injective n → (∀ i, 0 < n i) →
      (∀ i, ‖dyn c (n i+1)‖^2 ≤ K*((i:ℝ)+1)) →
      (∀ i, ∀ j < (n i+1)/2, timed c j ≤ 36*timed c (n i) →
        Φ ‖dyn c (n i+1)‖*‖critical (n i) c‖ < ‖critical j c‖) →
      Ample c := by
  obtain ⟨Φ,h,u,G⟩ := half_sequence
  refine ⟨fun x ↦ Φ x+2,fun i j l ↦ add_le_add_left (h l) _,
    fun x ↦ by linarith only [u x],?_⟩
  intro c K n s p l t b a
  exact G s p l t b (fun i ↦ timed_half (no_short_of_out s (n i)) (a i))

end
end MandelbrotArea.Periods.Surgery.RootFloor
