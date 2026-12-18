module

public import MandelbrotArea.Divisors
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cancellation at the endpoint

Write L(x) for the generating function of all iterate tests, including
repeats. The difference 2 L(x) - 4 L(x²) has a finite limit at 1,
even though the individual terms diverge.
-/

open Filter Set Function MeasureTheory
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def L (x : ℝ) := ∑' n : ℕ, volume.real (test n) * x^n

private def term (x : ℝ) (q n : ℕ) :=
  (if 0 < n ∧ q ∣ n then volume.real (layer q) else 0) * x^n

private lemma term_sum {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Summable (uncurry (term x)) := by
  have h := period_sum.summable.mul_of_nonneg
    (summable_geometric_of_lt_one hx h1) (fun _ ↦ measureReal_nonneg) (fun n ↦ pow_nonneg hx n)
  refine h.of_nonneg_of_le ?_ ?_
  · rintro ⟨q,n⟩
    simp only [uncurry_apply_pair,term]
    split <;> exact mul_nonneg (by positivity) (pow_nonneg hx _)
  · rintro ⟨q,n⟩
    simp only [uncurry_apply_pair,term]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right measureReal_nonneg (pow_nonneg hx _)

private lemma row {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (q : ℕ) :
    ∑' n, term x q n = volume.real (layer q) * x^q / (1 - x^q) := by
  by_cases hq : q = 0
  · simp [hq, layer_zero, term]
  have pos := Nat.pos_of_ne_zero hq
  have inj : Injective (fun k : ℕ ↦ q*(k+1)) :=
    fun _ _ he ↦ Nat.succ.inj (Nat.mul_left_cancel pos he)
  have sub : support (term x q) ⊆ range (fun k : ℕ ↦ q*(k+1)) := by
    intro n hn
    have hn' : 0 < n ∧ q ∣ n := by
      by_contra h
      exact hn (by simp [term,h])
    obtain ⟨k,e⟩ := hn'.2
    cases k with
    | zero => simp [e] at hn'
    | succ k => exact ⟨k,e.symm⟩
  rw [← inj.tsum_eq sub]
  have e (k : ℕ) : term x q (q*(k+1)) =
      (volume.real (layer q) * x^q) * (x^q)^k := by
    simp only [term, Nat.mul_pos pos (Nat.succ_pos k), dvd_mul_right, and_self,
      ite_true, pow_mul, pow_succ', mul_assoc]
  simp only [e, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hx q)
    (pow_lt_one₀ hx h1 hq), div_eq_mul_inv]

public theorem lambert {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    L x = ∑' q, volume.real (layer q) * x^q / (1 - x^q) := by
  unfold L
  simp only [divisor_transform, ← tsum_mul_right, ← row hx h1]
  exact (term_sum hx h1).tsum_comm

private lemma lambert_summable {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Summable (fun q ↦ volume.real (layer q) * x^q / (1 - x^q)) := by
  simp only [← row hx h1]
  exact (term_sum hx h1).prod

private lemma combine {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) (v : ℝ) :
    2 * (v*u/(1-u)) - 4 * (v*u^2/(1-u^2)) = v * (2*u/(1+u)) := by
  have p : 0 < 1-u := sub_pos.mpr h1
  have r : 0 < 1+u := by positivity
  rw [show 1-u^2=(1-u)*(1+u) by ring]
  field_simp
  ring

/-- Telescoping in the iterate test converts a pole to a bounded weight. -/
public theorem lambert_difference {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    2 * L x - 4 * L (x^2) = ∑' q, volume.real (layer q) * (2*x^q/(1+x^q)) := by
  have h2 := pow_lt_one₀ hx h1 (by decide : 2 ≠ 0)
  rw [lambert hx h1, lambert (sq_nonneg x) h2, ← tsum_mul_left, ← tsum_mul_left,
    ← ((lambert_summable hx h1).mul_left 2).tsum_sub
      ((lambert_summable (sq_nonneg x) h2).mul_left 4)]
  apply tsum_congr
  intro q
  by_cases e : q = 0
  · simp [e,layer_zero]
  rw [← pow_mul, Nat.mul_comm 2 q, pow_mul]
  exact combine (pow_nonneg hx q) (pow_lt_one₀ hx h1 e) _

/-- Direct evaluation of the finite endpoint combination by dominated
convergence. No assumption on the exceptional locus is needed. -/
public theorem lambert_endpoint :
    Tendsto (fun x ↦ 2 * L x - 4 * L (x^2)) (𝓝[<] 1)
      (𝓝 (∑' q, volume.real (layer q))) := by
  let f (x : ℝ) (q : ℕ) := volume.real (layer q) * (2*x^q/(1+x^q))
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x ∧ x < 1 := Ioo_mem_nhdsLT zero_lt_one
  have lim : Tendsto (fun x ↦ ∑' q, f x q) (𝓝[<] 1)
      (𝓝 (∑' q, volume.real (layer q))) := by
    refine tendsto_tsum_of_dominated_convergence period_sum.summable ?_ ?_
    · intro q
      have h : ContinuousAt (fun x ↦ f x q) 1 :=
        continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id.pow q)).div
          (continuousAt_const.add (continuousAt_id.pow q)) (by simp))
      have e : f 1 q = volume.real (layer q) := by simp [f]; ring
      exact e ▸ h.continuousWithinAt (s := Iio 1)
    · filter_upwards [near] with x h q
      have h0 := pow_nonneg h.1.le q
      have le := pow_le_one₀ h.1.le h.2.le (n := q)
      have u : 2*x^q/(1+x^q) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      unfold f
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right measureReal_nonneg u
  refine lim.congr' ?_
  filter_upwards [near] with x h using (lambert_difference h.1.le h.2).symm

end
end MandelbrotArea.Periods
