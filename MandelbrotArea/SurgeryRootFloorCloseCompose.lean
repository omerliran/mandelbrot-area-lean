module

public import MandelbrotArea.SurgeryRootFloorLateMinimum
public import MandelbrotArea.SurgeryRootFloorFirstLoss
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
# Joining inverse segments at a nearby point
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

/-- Compose at a visit l close to the terminal point. No derivative
estimate at l has to be supplied. -/
public theorem close_compose (s : c ∉ attracting) (u : i ≤ l) (o : l ≤ n)
    (h : Backward.Inverse c (critical n c) (critical l c) (n-l) R)
    (w : dist (critical l c) (critical n c) ≤ R)
    (q : Backward.Inverse c (critical l c) (critical i c) (l-i) d)
    (p : 0 < d) (b : d ≤ R) :
    Backward.Inverse c (critical n c) (critical i c) (n-i) (d/32) := by
  obtain ⟨f,F,a⟩ := h
  have y := F.pos
  have m := Visits.radius_le (no_short_of_out s n _ (Nat.sub_le ..)) F one_pos le_rfl
  rw [a] at m
  have v : ‖deriv f 0‖ ≤ 8*R := by linarith only [m,w]
  let δ := d/(32*R)
  have e : 0 < δ := by unfold δ; positivity
  have B : δ ≤ 1/2 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith only [b,p]
  have L : 4*‖deriv f 0‖*δ ≤ d := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right v p.le]
  have X := disk_compose q F a e B L
  rwa [show n-l+(l-i) = n-i by omega,show R*δ = d/32 by unfold δ; field_simp] at X

public lemma close_compare (s : c ∉ attracting) (l : i ≤ n)
    (h : Backward.Inverse c (critical n c) (critical i c) (n-i) R) :
    R*‖dyn c i‖ ≤ 4*(dist (critical i c) (critical n c)+R)*‖dyn c n‖ := by
  obtain ⟨g,H,w⟩ := h
  have f := Visits.radius_le (no_short_of_out s n _ (Nat.sub_le ..)) H one_pos le_rfl
  have j := H.slope Charts.center_mem
  rw [w] at f j
  have b : ‖deriv g 0‖ ≤ 4*(dist (critical i c) (critical n c)+R) := by linarith only [f]
  rw [chain_rule l,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  rw [mul_comm ‖deriv g 0‖,j]

end
end MandelbrotArea.Periods.Surgery.RootFloor
