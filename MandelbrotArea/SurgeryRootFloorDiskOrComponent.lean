module

public import MandelbrotArea.SurgeryRootFloorFullFloor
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
# A component or a uniform inverse disk from every fixed initial fraction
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

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

/-- A fixed fraction of the orbit need only clear twice the
terminal radius. Either there is a component or the entire
critical orbit up to that time has a uniform inverse disk. -/
public theorem disk_or_component (b : ℕ) (a : 1 ≤ K) :
    ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < D ∧
      ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting → n+1 ≤ b*t →
      (∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K →
      (∃ U : ↑components, t < period U ∧ period U ≤ n+1 ∧ score c U ≤ D) ∨
      Backward.Inverse c (critical n c) c n (δ*‖critical n c‖) := by
  obtain ⟨μ,D,p,_,v,Y⟩ := full_floor b a
  obtain ⟨δ,u,w,F⟩ := fraction_disk b (half_pos p)
  refine ⟨δ,D,u,w,v,?_⟩
  intro c n t s I H k
  by_cases W : MissesScore c t n D
  · have o := norm_pos_iff.mpr (LocalSize.no_zero s n)
    have M := Y s (half_pos o) I (fun i l ↦ by linarith only [H i l]) (by linarith) k W
    apply Or.inr
    apply F s I H
    intro i _ h
    linarith only [M i (by omega)]
  unfold MissesScore at W
  push Not at W
  exact Or.inl W

public theorem shield_or_component (b : ℕ) (a : 1 ≤ K) :
    ∃ B D : ℝ, 1 ≤ B ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → (∀ i < t, 2*‖critical n c‖ ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K →
      (∃ U : ↑components, t < period U ∧ period U ≤ n+1 ∧ score c U ≤ D) ∨
      Shielded c n B := by
  obtain ⟨δ,D,u,v,w,Y⟩ := disk_or_component b a
  exact ⟨2*K/δ,D,(le_div_iff₀ u).mpr (by linarith only [a,v]),w,
    fun s I H k ↦ (Y s I H k).imp_right (disk_shield s u v k)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
