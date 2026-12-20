module

public import MandelbrotArea.SurgeryRootFloorLinkedVisit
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
# Two simultaneous comparisons arbitrarily late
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

public lemma compare_tags (u : 2 ≤ A) (a : 0 < r) (y : r ≤ A*R)
    (e : ⌊A*d/r⌋₊ ≤ ⌊A*R/r⌋₊) : d ≤ A*R := by
  have b : 0 < A := by linarith only [u]
  have l : 0 < R := pos_of_mul_pos_right (a.trans_le y) b.le
  have v : A*d/r < A*R/r+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add_left ((Nat.cast_le.mpr e).trans (Nat.floor_le (by positivity))) _)
  rw [div_lt_iff₀ a,add_mul,div_mul_cancel₀ _ a.ne'] at v
  apply le_of_mul_le_mul_left _ b
  linarith only [v,y,mul_le_mul_of_nonneg_right u (mul_nonneg b.le l.le)]

/-- With both earlier values bounded by multiples of the new values,
the initial finite segment can eventually be discarded. No boundedness
or convergence of either positive sequence is needed. -/
public theorem late_pair (F G : ℕ → ℝ) (p : ∀ i, 0 < F i) (q : ∀ i, 0 < G i)
    (u : 2 ≤ A) (v : 2 ≤ B) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∃ i < n, F i ≤ A*F n ∧ G i ≤ B*G n) →
      ∃ i, t ≤ i ∧ i < n ∧ F i ≤ A*F n ∧ G i ≤ B*G n := by
  by_contra h
  let R := fun i n ↦ F i ≤ A*F n ∧ G i ≤ B*G n
  have s : ∃ᶠ n : ℕ in atTop, ∃ i ∈ Iio t, R i n ∧ t ≤ n ∧
      ¬ ∃ j, t ≤ j ∧ j < n ∧ R j n := by
    apply ((not_eventually.mp h).and_eventually (eventually_ge_atTop t)).mono
    rintro n ⟨w,d⟩
    obtain ⟨⟨i,l,e⟩,b⟩ := not_imp.mp w
    exact ⟨i,lt_of_not_ge fun a ↦ b ⟨i,a,l,e⟩,e,d,b⟩
  obtain ⟨i,_,a⟩ := (finite_Iio _).frequently_exists.mp s
  obtain ⟨φ,y,hφ⟩ := extraction_of_frequently_atTop a
  let tag := fun n ↦ (⌊A*F (φ n)/F i⌋₊,⌊B*G (φ n)/G i⌋₊)
  obtain ⟨j,k,jk,w⟩ := wellQuasiOrdered_le tag
  exact (hφ k).2.2 ⟨φ j,(hφ j).2.1,y jk,compare_tags u (p i) (hφ k).1.1 w.1,
    compare_tags v (q i) (hφ k).1.2 w.2⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
