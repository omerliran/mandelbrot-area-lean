module

public import MandelbrotArea.SurgeryRootFloorFractionDisk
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
# Precritical protection from a factor two test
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

/-- The disk gives both an absolute floor for the exit derivative
and a bound on all earlier preimages. -/
public theorem disk_protection (s : c ∉ attracting) (o : δ ≤ 1)
    (Y : Backward.Inverse c (critical n c) c n (δ*‖critical n c‖)) :
    δ ≤ 2*scaleCost*‖dyn c (n+1)‖ ∧
    ∀ i ≤ n, ∀ x, (quad c)^[i] x = 0 →
      δ*‖critical n c‖^2 ≤ 2*‖dyn c (n+1)‖*dist x c := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  obtain ⟨g,F,G⟩ := Y
  have a := F.slope Charts.center_mem
  rw [G] at a
  change ‖dyn c n‖*‖deriv g 0‖ = _ at a
  have e := mul_le_of_le_one_left p.le o
  rw [critical_step]
  constructor
  · apply le_of_mul_le_mul_right _ p
    linarith only [a,mul_le_mul_of_nonneg_left (inverse_size s F G e) (norm_nonneg (dyn c n))]
  intro i b x w
  have h := mul_le_mul_of_nonneg_left (inverse_quarter F G e b w) (norm_nonneg (dyn c n))
  linarith only [mul_le_mul_of_nonneg_right (a.ge.trans h) p.le]

public theorem disk_shield (s : c ∉ attracting) (u : 0 < δ) (v : δ ≤ 1)
    (b : ‖dyn c (n+1)‖ ≤ K)
    (Y : Backward.Inverse c (critical n c) c n (δ*‖critical n c‖)) :
    Shielded c n (2*K/δ) := by
  intro i a x w
  rw [div_mul_eq_mul_div,le_div_iff₀' u]
  exact ((disk_protection s v Y).2 i a x w).trans
    (mul_le_mul_of_nonneg_right (by linarith only [b]) dist_nonneg)

public theorem half_orbit_shield (k : 1 ≤ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ K →
      (∀ i < (n+1)/2, 2*‖critical n c‖ ≤ ‖critical i c‖) → Shielded c n B := by
  obtain ⟨δ,p,v,Y⟩ := half_orbit_disk
  exact ⟨2*K/δ,(le_div_iff₀ p).mpr (by linarith only [k,v]),
    fun s h e ↦ disk_shield s p v h (Y s e)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
