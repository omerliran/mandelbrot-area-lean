module

public import MandelbrotArea.StationaryIsometry
public import MandelbrotArea.StationaryOrbit
public import MandelbrotArea.StationaryCompose
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# Rotation and translation alternatives for the limiting configuration
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι}

@[expose] public def Translations (A : ι → Focus) (U : Ultrafilter ι) : Prop :=
  ∀ {k : ι → ℕ} {a b : ℂ}, Track A (U : Filter ι) k a b → b = 1

variable (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))

include mu

/-- If one limiting isometry has a rotational part, all marks have
bounded distance from zero, by commutation. -/
public theorem rotation_finite (rot : ¬ Translations A U) : (E A U).Finite := by
  unfold Translations at rot
  push Not at rot
  obtain ⟨k,a,b,t,ne⟩ := rot
  have p : 0 < ‖1-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  apply (E_finite (A := A) (U := U) (isCompact_closedBall 0 (2 * ‖a‖ / ‖1-b‖))).subset
  intro z h
  obtain ⟨j,d,v⟩ := orbit mu h
  refine ⟨mem_closedBall_zero_iff.mpr ((le_div_iff₀ p).mpr ?_),h⟩
  have id : z*(1-b) = (1-d)*a := by linear_combination -(t.commute mu v)
  rw [← norm_mul,id,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_one,v.unit mu]; norm_num)

/-- Without a rotational part the marked set is closed under addition. -/
public lemma Translations.add (tr : Translations A U) {a c : ℂ}
    (m : a ∈ E A U) (n : c ∈ E A U) : a+c ∈ E A U := by
  obtain ⟨k,b,t⟩ := orbit mu m
  obtain ⟨j,d,v⟩ := orbit mu n
  obtain ⟨r,u⟩ := t.compose mu v
  simpa only [tr t,one_mul] using u.mem

public lemma Translations.neg (tr : Translations A U) {a : ℂ}
    (m : a ∈ E A U) : -a ∈ E A U := by
  by_cases h : a = 0
  · simpa [h] using m
  obtain ⟨k,b,t⟩ := orbit mu m
  obtain ⟨j,c,d,v,e⟩ := t.reverse mu h
  rw [tr v,one_mul] at e
  exact (eq_neg_of_add_eq_zero_left e) ▸ v.mem

public lemma Translations.int (tr : Translations A U) (m : ℤ) : (m:ℂ) ∈ E A U := by
  have nat (n : ℕ) : (n:ℂ) ∈ E A U := by
    induction n with
    | zero => simpa using zero_mem_E A U
    | succ n h => simpa using tr.add mu h (one_mem_E A U)
  cases m with
  | ofNat n => simpa using nat n
  | negSucc n => simpa using tr.neg mu (nat (n+1))

/-- Real translation vectors are integral, since one is a shortest vector. -/
public lemma Translations.real (tr : Translations A U) {a : ℂ}
    (m : a ∈ E A U) (r : a.im = 0) : ∃ k : ℤ, a = k := by
  let k := ⌊a.re⌋
  have low : (k:ℝ) ≤ a.re := Int.floor_le _
  have high : a.re < k+1 := Int.lt_floor_add_one _
  refine ⟨k,?_⟩
  by_contra ne
  have h := E_unit (tr.add mu m (tr.neg mu (tr.int mu k)))
    (sub_ne_zero.mpr ne)
  have eq : a - (k:ℂ) = ((a.re - (k:ℝ) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [r]
  rw [← sub_eq_add_neg,eq,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr low)] at h
  linarith

end Focus

end
end MandelbrotArea.Periods.Stationary
