module

public import MandelbrotArea.SurgeryRootFloorHalfForward
public import MandelbrotArea.OrbitPowerRestart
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
# A linear distance penalty on the second half of the orbit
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

/-- The latest target admits a visit in the second half with a
disk of exclusion growing linearly with the length saved. -/
public theorem sloping_minimum (c : ℂ) (n : ℕ) (p : 0 < R)
    (h : ∀ j < (n+1)/2, R ≤ dist (critical j c) (critical n c)) :
    ∃ l ≤ n, (n+1)/2 ≤ l ∧ 2*dist (critical l c) (critical n c) ≤ R ∧
      ∀ i < l, ∀ j < l-i, ((i:ℝ)+1)*R ≤
        ((n:ℝ)+1)*dist (critical j c) (critical l c) := by
  let d (j : ℕ) := dist (critical j c) (critical n c)
  let f (j : ℕ) := ((n:ℝ)+1)*d j + ((j:ℝ)+1)*R
  have a : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨l,e,b⟩ := Finset.exists_min_image _ f ⟨n,a⟩
  have y := Finset.mem_range.mp e
  have N : (0:ℝ) < n+1 := by positivity
  have g := b n a
  have z : d n = 0 := dist_self _
  unfold f at g
  rw [z,mul_zero,zero_add] at g
  have u : (n+1)/2 ≤ l := by
    by_contra! t
    have v : R ≤ d l := h l t
    linarith only [g,mul_le_mul_of_nonneg_left v N.le,
      show 0 < ((l:ℝ)+1)*R by positivity]
  refine ⟨l,by omega,u,?_,?_⟩
  · have v : (n:ℝ)+1 ≤ 2*((l:ℝ)+1) := by exact_mod_cast (show n+1 ≤ 2*(l+1) by omega)
    apply le_of_mul_le_mul_left _ N
    change ((n:ℝ)+1)*(2*d l) ≤ _
    linarith only [g,mul_le_mul_of_nonneg_right v p.le]
  intro i I j J
  have m := b j (Finset.mem_range.mpr (by omega))
  have v : (j:ℝ)+(i+1) ≤ l := by exact_mod_cast (show j+(i+1) ≤ l by omega)
  have G : d j ≤ dist (critical j c) (critical l c) + d l := dist_triangle _ _ _
  unfold f at m
  linarith only [m,mul_le_mul_of_nonneg_right v p.le,mul_le_mul_of_nonneg_left G N.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
