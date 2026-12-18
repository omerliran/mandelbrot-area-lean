module

public import MandelbrotArea.DiskPropagation
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuation of exponential decay at regular time intervals

A bounded analytic family inherits a geometric estimate after
increasing the time step by a fixed integer. The loss in the
exponent depends only on the ratio of the two radii.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

variable {f : ℕ → ℂ → ℂ}

@[expose] public def decay (f : ℕ → ℂ → ℂ) : Set ℂ :=
  {a | ∃ r : ℝ, 0 < r ∧ ∃ m : ℕ, 0 < m ∧
    ∀ j : ℕ, 0 < j → ∀ c ∈ ball a r, ‖f (j*m) c‖ ≤ 4/2^j}

public lemma decay_open (f : ℕ → ℂ → ℂ) : IsOpen (decay f) := by
  rw [Metric.isOpen_iff]
  rintro a ⟨r,p,m,b,v⟩
  refine ⟨r,p,fun z hz ↦ ?_⟩
  have l := mem_ball.mp hz
  exact ⟨r-dist z a,sub_pos.mpr l,m,b,fun j g c d ↦
    v j g c (ball_subset_ball' (by linarith : r-dist z a + dist z a ≤ r) d)⟩

public lemma double_step {j : ℕ} (p : 0 < j) (l : A ≤ B^(2*j)) (b : 0 < B)
    (u : 4*B^2 ≤ 2^k) :
    4/2^(2*j) + A * (4/2^(j*k)) ≤ 4/2^j := by
  have v : 2^(2*j) * B^(2*j) ≤ (2:ℝ)^(j*k) := by
    rw [pow_mul,pow_mul,← mul_pow,mul_comm j k,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; exact u) _
  have w : A * (4/2^(j*k)) ≤ 4/2^(2*j) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ 2^(2*j))]
  have h : 2*2^j ≤ (2:ℝ)^(2*j) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply (add_le_add_right w _).trans
  field_simp
  linarith

public lemma transfer (d : ∀ j, AnalyticOnNhd ℂ (f j) (ball a R))
    (u : ∀ j, ∀ z ∈ ball a R, ‖f j z‖ ≤ 4)
    (h : a ∈ decay f) (p : 0 < R) (m : x ∈ ball a (R/8)) : x ∈ decay f := by
  obtain ⟨r,e,i,g,l⟩ := h
  let s := min r R
  have q : 0 < s := lt_min e p
  let B := 1+R/(2*s)
  have b : 0 < B := by unfold B; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*B^2) (by norm_num : (1:ℝ) < 2)
  have y := hk.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ k))
  refine ⟨R/8,by positivity,(k+1)*i,by positivity,fun j t z v ↦ ?_⟩
  obtain ⟨K,w,o,a₁⟩ := propagation_cost a q (min_le_right r R) (2*j)
  have a₂ : z ∈ ball a (R/4) :=
    mem_ball.mpr (by linarith [mem_ball.mp m,mem_ball.mp v,dist_triangle z x a])
  rw [← Nat.mul_assoc]
  exact (a₁ _ 4 _ (by norm_num) (by positivity) (d _) (u _) (fun c hc ↦
    l (j*(k+1)) (by positivity) c (ball_subset_ball (min_le_left r R) hc)) z a₂).trans
    (double_step t o b y)

public theorem spread {U : Set ℂ} (h : IsPreconnected U) (l : U ⊆ interior M)
    (d : ∀ j, ∀ z, AnalyticAt ℂ (f j) z) (u : ∀ j, ∀ z ∈ M, ‖f j z‖ ≤ 4)
    (e : a ∈ decay f) (v : a ∈ U) : U ⊆ decay f := by
  refine h.subset_of_closure_inter_subset (decay_open f) ⟨a,v,e⟩ ?_
  rintro x ⟨hx,g⟩
  obtain ⟨R,p,m⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (l g))
  obtain ⟨z,hz,b⟩ := Metric.mem_closure_iff.mp hx (R/2/8) (by positivity)
  have t : ball z (R/2) ⊆ M := (ball_subset_ball' (by linarith [dist_comm x z])).trans m
  exact transfer (fun j c _ ↦ d j c) (fun j c s ↦ u j c (t s))
    hz (half_pos p) (mem_ball.mpr b)

end
end MandelbrotArea.Periods.CenterCount
