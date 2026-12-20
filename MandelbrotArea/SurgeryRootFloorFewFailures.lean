module

public import MandelbrotArea.SurgeryRootFloorApproximateRecord
public import MandelbrotArea.SurgeryRootFloorUnshieldedRepeat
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
# An inverse at an approximate minimum from a finite bound on earlier failures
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

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}


/-- With at most k earlier bad visits, the approximate minimum has
a uniform disk, an exit derivative floor, and a preimage bound. -/
public theorem few_failures (k m : ℕ) (p : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/4 ∧ ∀ {c : ℂ} {n t : ℕ},
      c ∉ attracting → n < 2^m*t → t ≤ n →
      (∀ i < n, (1-γ)*‖critical n c‖ ≤ ‖critical i c‖) →
      (failedVisits c n t η).card ≤ k →
      Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) ∧
      γ ≤ 2*scaleCost*‖dyn c (n+1)‖ ∧
      ∀ i ≤ n, ∀ x, (quad c)^[i] x = 0 →
        γ*‖critical n c‖^2 ≤ 2*‖dyn c (n+1)‖*dist x c := by
  obtain ⟨γ,a,b,H⟩ := approximate_record (k+1) m p
  refine ⟨γ,a,b,?_⟩
  intro c n t s I J h f
  have q : Backward.Inverse c (critical n c) c n (γ*‖critical n c‖) :=
    Classical.byContradiction fun u ↦ (Nat.not_succ_le_self k) ((H s I J h u).trans f)
  exact ⟨q,disk_protection s (by linarith only [b]) q⟩

public theorem crowded_record (k m : ℕ) (a : 1 ≤ K) (p : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n t : ℕ},
      c ∉ attracting → n < 2^m*t → t ≤ n →
      (∀ i < n, ‖critical n c‖ ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K → ¬ Shielded c n B →
      k ≤ (failedVisits c n t η).card := by
  obtain ⟨γ,u,v,H⟩ := approximate_record k m p
  refine ⟨2*K/γ,(le_div_iff₀ u).mpr (by linarith only [v,a]),?_⟩
  intro c n t s I J h b f
  refine H s I J (fun i l ↦ ?_) (fun q ↦ f (disk_shield s u (by linarith only [v]) b q))
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [u])).trans (h i l)

end
end MandelbrotArea.Periods.Surgery.RootFloor
