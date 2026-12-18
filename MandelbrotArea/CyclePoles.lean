module

public import MandelbrotArea.DoublePoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cycle obstruction

A rational differential with a double pole at each attracting cycle point
cannot be invariant. A neighborhood of each pole is disjoint from the
escaping set, on which the pullback argument applies.
-/

open Function Filter Metric Set
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

variable {c p : ℂ} {q : ℕ}

public theorem Esc.large {z : ℂ} (h : Esc c z) (hc : c ∈ M) :
    Tendsto (fun n ↦ ‖(quad c)^[n] z‖) atTop atTop := by
  obtain ⟨n,h⟩ := h
  have b (j : ℕ) : 3 + (j:ℝ) ≤ ‖(quad c)^[j+n] z‖ := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Nat.succ_add,iterate_succ_apply',Nat.cast_succ]
      let x := (quad c)^[j+n] z
      have k : ‖c‖ ≤ 2 := critical_bound hc 0
      have t := norm_sub_norm_le (x^2) (-c)
      rw [norm_pow,norm_neg,sub_neg_eq_add] at t
      change _ ≤ ‖x^2+c‖
      change 3 + (j:ℝ) ≤ ‖x‖ at ih
      nlinarith [show 0 ≤ (j:ℝ) by positivity]
  apply Filter.tendsto_atTop.2
  intro t
  obtain ⟨m,hm⟩ := exists_nat_gt t
  filter_upwards [eventually_ge_atTop (m+n)] with i hi
  have e := b (i-n)
  rw [Nat.sub_add_cancel (by omega)] at e
  have l : (m:ℝ) ≤ ↑(i-n) := by exact_mod_cast (show m ≤ i-n by omega)
  linarith

public theorem cycle_separated (a : Attracts c p q) (i : ℕ) (hi : i < q) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, Esc c z → d ≤ ‖z - (quad c)^[i] p‖ := by
  obtain ⟨μ,hd,hm⟩ := a.derivative
  obtain ⟨_,_,_,r,hr,near⟩ := trapping_disk le_rfl ((state c p q).1.trans a.fix)
    (by rwa [(state c p q).2.unique hd])
  have con : Continuous (quad c) := continuous_iff_continuousAt.mpr
    fun z ↦ (quad_deriv c z).continuousAt
  have fixed : (quad c)^[q-i] ((quad c)^[i] p) = p := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hi.le,a.fix]
  have s : ∀ᶠ z in 𝓝 ((quad c)^[i] p), (quad c)^[q-i] z ∈ ball p r :=
    (con.iterate (q-i)).continuousAt.eventually (by rw [fixed]; exact ball_mem_nhds _ hr)
  obtain ⟨d,h,step⟩ := Metric.eventually_nhds_iff.mp s
  refine ⟨d,h,fun z ez ↦ le_of_not_gt fun small ↦ ?_⟩
  have trap := near.self_of_nhds.1
  have b (n : ℕ) : (quad c)^[q*n+(q-i)] z ∈ closedBall p r := by
    rw [iterate_add_apply,iterate_mul]
    exact (trap.iterate n) (ball_subset_closedBall (step (by rwa [dist_eq_norm])))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ez.large a.mem).eventually (eventually_gt_atTop (r+‖p‖)))
  have l := hN (q*N+(q-i)) ((Nat.le_mul_of_pos_left N a.pos).trans (Nat.le_add_right _ _))
  have u := mem_closedBall.mp (b N)
  rw [dist_eq_norm] at u
  linarith [norm_sub_norm_le ((quad c)^[q*N+(q-i)] z) p]

public lemma pole_bound (a : Attracts c p q) (b : ℕ → ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, Esc c z → ‖differential q (fun i ↦ (quad c)^[i] p) b z‖ ≤ K := by
  have h (i : ℕ) : ∃ d : ℝ, 0 < d ∧ (i < q →
      ∀ z, Esc c z → d ≤ ‖z - (quad c)^[i] p‖) := by
    by_cases e : i < q
    · obtain ⟨d,hd,l⟩ := cycle_separated a i e
      exact ⟨d,hd,fun _ ↦ l⟩
    · exact ⟨1,one_pos,fun u ↦ (e u).elim⟩
  choose d pos low using h
  refine ⟨∑ i ∈ Finset.range q, (1/(d i)^2 + ‖b i‖/d i),
    Finset.sum_nonneg (fun i _ ↦ by have := pos i; positivity),?_⟩
  intro z hz
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_add_le _ _).trans
  have t := low i (Finset.mem_range.mp hi) z hz
  rw [norm_div,norm_one,norm_pow,norm_div]
  exact add_le_add (one_div_le_one_div_of_le (pow_pos (pos i) _) (pow_le_pow_left₀ (pos i).le t 2))
    (div_le_div_of_nonneg_left (norm_nonneg _) (pos i) t)

public theorem no_invariant (a : Attracts c p q) (b : ℕ → ℂ) :
    let Q := differential q (fun i ↦ (quad c)^[i] p) b
    ¬ ∀ x, Esc c x → Q x + Q (-x) = (2*x)^2 * Q (quad c x) := by
  intro Q inv
  have avoid (z : ℂ) (h : 3 < ‖z‖) (i : ℕ) (hi : i < q) : z ≠ (quad c)^[i] p := by
    obtain ⟨_,hd,far⟩ := cycle_separated a i hi
    have t := far z ⟨0,h.le⟩
    intro e
    rw [e,sub_self,norm_zero] at t
    exact hd.not_ge t
  obtain ⟨K,pK,bd⟩ := pole_bound a b
  exact double_pole a.pos b avoid fun z lo hi ↦ exterior_zero a.mem pK
    (fun x hx _ ↦ bd x hx) inv lo hi

end
end MandelbrotArea.Periods
