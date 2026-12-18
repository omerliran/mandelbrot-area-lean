module

public import MandelbrotArea.BandBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Real.OfDigits

/-!
# A dimension estimate from separation of digit sequences

Map the coded set onto the real unit interval by evaluation of base-b
digits. The first different digit supplies a Hölder exponent.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


open scoped NNReal ENNReal

public theorem digit_dimension {X : Type*} [MetricSpace X] {b N : ℕ}
    (hb : 1 < b) (hn : 0 < N) (f : (ℕ → Fin b) → X)
    {K : ℝ} (hk : 0 < K)
    (sep : ∀ (v w : ℕ → Fin b) (n : ℕ), (∀ i < n, v i = w i) → v n ≠ w n →
      ((b:ℝ)^n)⁻¹ ^ N ≤ K*dist (f v) (f w)) :
    1/(N:ℝ≥0∞) ≤ dimH (range f) := by
  classical
  have pos : 0 < b := by omega
  let _ : NeZero b := ⟨pos.ne'⟩
  have h (v w : ℕ → Fin b) :
      dist (Real.ofDigits v) (Real.ofDigits w) ^ N ≤ K*dist (f v) (f w) := by
    by_cases e : v = w
    · simp [e,zero_pow hn.ne']
    have ex := not_forall.mp (mt funext e)
    have a : ∀ i < Nat.find ex, v i = w i :=
      fun _ j ↦ not_not.mp (Nat.find_min ex j)
    have l := Real.abs_ofDigits_sub_ofDigits_le a
    rw [Real.dist_eq]
    exact (pow_le_pow_left₀ (abs_nonneg _) l N).trans
      (sep v w _ a (Nat.find_spec ex))
  have inj : Injective f := by
    intro v w e
    by_contra ne
    have ex := not_forall.mp (mt funext ne)
    have z := sep v w (Nat.find ex) (fun _ j ↦ not_not.mp (Nat.find_min ex j)) (Nat.find_spec ex)
    rw [e,dist_self,mul_zero] at z
    exact z.not_gt (by positivity)
  let g : X → ℝ := fun x ↦ Real.ofDigits (invFun f x)
  have ev (v : ℕ → Fin b) : g (f v) = Real.ofDigits v := by
    exact congrArg Real.ofDigits (leftInverse_invFun inj v)
  let r : ℝ≥0 := (N:ℝ≥0)⁻¹
  let C : ℝ≥0 := ⟨K^(r:ℝ),by positivity⟩
  have positive : 0 < r := by unfold r; positivity
  have holder : HolderOnWith C r g (range f) := by
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩
    rw [edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal (p := C),← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [ev,ev,show (C:ℝ) = K^(r:ℝ) from rfl,
      ← Real.mul_rpow hk.le dist_nonneg]
    rw [show (r:ℝ) = (N:ℝ)⁻¹ by simp [r],
      Real.le_rpow_inv_iff_of_pos dist_nonneg (by positivity) (by positivity),Real.rpow_natCast]
    exact h v w
  have sub : Icc (0:ℝ) 1 ⊆ g '' range f := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Real.ofDigits_SurjOn hb hx
    exact ⟨f v,⟨v,rfl⟩,ev v⟩
  have l := (dimH_mono sub).trans (holder.dimH_image_le positive)
  rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one),
    Module.finrank_self,Nat.cast_one,
    ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast positive.ne'))
      (Or.inl ENNReal.coe_ne_top),one_mul] at l
  change (↑((N:ℝ≥0)⁻¹):ℝ≥0∞) ≤ _ at l
  rw [← one_div,ENNReal.coe_div (by positivity),ENNReal.coe_one,ENNReal.coe_natCast] at l
  exact l

end
end MandelbrotArea.Periods.Renorm
