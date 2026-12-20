module

public import MandelbrotArea.SurgeryRootFloorPhaseChange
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
# Copies of the initial reciprocal derivatives after each small visit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- First precritical cutoff for a disk scaled to the visit radius.
All indices below m have no root in that disk. -/
public structure Sample (c : ℂ) (m : ℕ) (r : ℝ) : Prop where
  before : ∀ i, ‖critical i c‖ ≤ r → m ≤ i
  gap : ∀ {i j}, ‖critical i c‖ ≤ r → ‖critical j c‖ ≤ r → i < j → m+(i+1) ≤ j
  copy : ∀ {i}, ‖critical i c‖ ≤ r →
    (∑ k ∈ Finset.range (m+1),
      ‖dyn c (i+1)*(dyn c (k+(i+1)))⁻¹ - (dyn c k)⁻¹‖) ≤ weights c m / 2

public theorem sample :
    ∃ A : ℝ, Rescaling.Span.scaleCost ≤ A ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → ‖critical n c‖ ≤ r →
      ∃ m ≤ n, Sample c m r ∧ ∃ z, (quad c)^[m] z = 0 ∧ dist z c ≤ A*r^2 := by
  obtain ⟨K,t,H⟩ := phase_change
  let B := 8*K
  have b : 8 ≤ B := by unfold B;linarith only [t]
  have p : 1 ≤ B := by linarith only [b]
  let A := LastDisk.width*B
  have a : Rescaling.Span.scaleCost ≤ A := by
    unfold A
    refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans width_one) p)
    unfold LastDisk.width
    linarith only [Rescaling.Span.scale_one]
  refine ⟨A,a,?_⟩
  intro c n r s v l
  let R := √(B*r^2)
  have u := one_pos.trans_le p
  have q : 0 < R := by unfold R;positivity
  have D : R^2 = B*r^2 := Real.sq_sqrt (by positivity)
  have E : r ≤ R := le_of_sq_le_sq (D ▸ le_mul_of_one_le_left (sq_nonneg r) p) q.le
  let P := fun j ↦ ∃ z, (quad c)^[j] z = 0 ∧ dist z c ≤ A*r^2
  have G (i) (e : ‖critical i c‖ ≤ r) : ∃ j ≤ i, P j := by
    obtain ⟨z,⟨j,J,W⟩,U⟩ := Rescaling.Span.first_root s i
    exact ⟨j,J,z,W,U.trans (mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) e 2)
      (sq_nonneg _) ((zero_le_one.trans Rescaling.Span.scale_one).trans a))⟩
  have N : ∃ j, P j := (G n l).imp fun _ h ↦ h.2
  let m := Nat.find N
  have M (i) (e : ‖critical i c‖ ≤ r) : m ≤ i := by
    obtain ⟨j,h,f⟩ := G _ e
    exact (Nat.find_min' N f).trans h
  have F : Clear c m R := by
    refine ⟨q,?_⟩
    intro i I z Z
    rw [D,← mul_assoc]
    exact lt_of_not_ge fun e ↦ Nat.find_min N I ⟨z,Z,e⟩
  refine ⟨m,M _ l,⟨M,?_,?_⟩,Nat.find_spec N⟩
  · intro i j x y h
    by_contra! g
    have V := F.lower s (show j-(i+1) < m by omega)
      (z:=critical (i+1) c) (by
        linarith only [MassClock.next x,pow_le_pow_left₀ v.le E 2,sq_nonneg R])
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel h,← critical_eq] at V
    linarith only [V,E,v,y]
  intro i e
  have J := MassClock.next e
  have V : dist (critical (i+1) c) c ≤ R^2/8 := by
    rw [D]
    linarith only [J,mul_le_mul_of_nonneg_right b (sq_nonneg r)]
  have I : K*dist (critical (i+1) c) c / R^2 ≤ 1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos q),D]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left J (zero_le_one.trans t),
      mul_nonneg (zero_le_one.trans t) (sq_nonneg r)]
  refine le_trans (le_of_eq ?_) ((H s F V).trans
    ((mul_le_mul_of_nonneg_right I (weights_pos c m).le).trans_eq (by ring)))
  apply Finset.sum_congr rfl
  intro j _
  rw [dyn_add c (i+1) j,mul_inv_rev,← mul_assoc,mul_inv_cancel₀
    (no_short_of_out s (i+1)).nonzero,one_mul]

end
end MandelbrotArea.Periods.Surgery.RootFloor
