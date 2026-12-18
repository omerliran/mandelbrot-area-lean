module

public import MandelbrotArea.PeakFunctions
import Ray.Koebe.DiskArea
import Ray.Koebe.Koebe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An exterior Cauchy transform detects boundary atoms

At every point accumulated by escaping points, the sum of the
weights at that point must vanish. The support may have interior,
and other atoms may accumulate on the point.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.SummableOrbit
noncomputable section

variable {c p z w : ℂ} {x b : ℕ → ℂ} {X : Set ℂ} {j n : ℕ} {d r : ℝ}

variable {f g : ℕ → ℂ}

variable {y : ℂ}

public theorem delta (a : c ∈ M) (h : Inside c x) (j : y ∈ closure {p | Esc c p}) :
    Good x (fun i ↦ if x i = y then 1 else 0) := by
  let R := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have pos (n) : 0 < R n := by unfold R; positivity
  have l (n) : R n ≤ 1 := by
    unfold R
    exact div_le_self zero_le_one (by simp)
  have t : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have e (n) : ∃ p, Esc c p ∧ ‖p-y‖ ≤ (R n)^2 := by
    obtain ⟨p,hp,d⟩ := Metric.mem_closure_iff.mp j _ (sq_pos_of_pos (pos n))
    rw [dist_comm,dist_eq_norm] at d
    exact ⟨p,hp,d.le⟩
  choose p v u using e
  choose g w b using fun n ↦ test_function a h (pos n) (l n) (v n) (u n)
  refine Good.limit w ?_ (fun n i ↦ (b n i).1)
  intro i
  by_cases m : x i = y
  · rw [ite_eq_left m,tendsto_iff_norm_sub_tendsto_zero]
    have q := (t.const_mul 272).sqrt
    rw [mul_zero,Real.sqrt_zero] at q
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (b n i).2.2 m) q
  · rw [ite_eq_right m,tendsto_zero_iff_norm_tendsto_zero]
    have q := (t.const_mul 341).div_const ‖x i-y‖
    rw [mul_zero,zero_div] at q
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) q
    rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr m)),mul_comm]
    exact (b n i).2.1

public theorem Silent.atom (s : Silent x b) (a : c ∈ M) (h : Inside c x)
    (j : y ∈ closure {p | Esc c p}) :
    HasSum (fun i ↦ if x i = y then b i else 0) 0 := by
  simpa only [mul_ite,mul_one,mul_zero] using (delta a h j s).mass

public theorem Silent.first (s : Silent x b) (a : c ∈ M) (h : Inside c x)
    (j : x 0 ∈ closure {p | Esc c p}) (p : ∀ i, 0 < i → x i ≠ x 0) : b 0 = 0 := by
  have v := s.atom a h j
  rw [← v.tsum_eq,tsum_eq_single 0,ite_eq_left rfl]
  intro i hi
  exact ite_eq_right (p i (Nat.pos_of_ne_zero hi))

end
end MandelbrotArea.Periods.SummableOrbit
