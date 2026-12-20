module

public import MandelbrotArea.SurgeryRootFloorBelow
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
# Coverage from a weighted comparison with earlier precritical points
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open Rescaling.Span

variable {N : ℕ} {I : Finset ℕ} {t ξ α K : ℝ}


public theorem single (k : 1 ≤ K) (N : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → 0 < n → ‖dyn c (n+1)‖ ≤ K → Below c n N δ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨A,F⟩ : ∃ A : ℝ, Sampling A := sample
  let ξ : ℝ := 2*(N:ℝ)
  have v : 0 ≤ ξ := by unfold ξ;positivity
  obtain ⟨m,l⟩ := exists_nat_gt ξ
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr l)))
  obtain ⟨L,D,t,p,H⟩ := High.exact_period k (div_pos (by positivity : 0 < 2*1*Real.exp ξ) g) m
  have a := scale_one.trans F.1
  have b := one_pos.trans_le a
  let δ := (1/(2*Real.exp (ξ*Real.log L)))/A^N
  have o : 0 < δ := by unfold δ;positivity
  refine ⟨δ,D,o,p,?_⟩
  intro c n s u e h
  have G := h.root (A:=A) s o
  have T : 1 ≤ L := by linarith only [t]
  have Y := Real.one_le_exp_iff.mpr (mul_nonneg v (Real.log_nonneg T))
  have U : δ*A^N = 1/(2*Real.exp (ξ*Real.log L)) := div_mul_cancel₀ _ (by positivity)
  have J : δ*A^N*Real.exp (ξ*Real.log L) < 1 := by
    rw [U,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [Y]
  have M : δ*A^N ≤ 1 := by
    rw [U,div_le_one (by positivity)]
    linarith only [Y]
  have V := G.deep F.1 s T J
  exact H s u e V ((G.weaken M).high F s (Powers.weaker V T) one_pos v l)

public theorem coverage (k : 1 ≤ K) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ Below c n N δ) → Ample c := by
  obtain ⟨δ,D,p,q,F⟩ := single k N
  refine ⟨δ,p,?_⟩
  intro c s h
  apply VariableDisk.repeated q
  apply (h.and_eventually (eventually_gt_atTop 0)).mono
  rintro n ⟨⟨e,y⟩,v⟩
  exact F s v e y

end
end MandelbrotArea.Periods.Surgery.RootFloor
