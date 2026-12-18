module

public import MandelbrotArea.ShortPeriods
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Multibrot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform positive proportions for exact critical orbits

Every fixed-radius boundary ball captures a positive fraction of
each high-period row. The threshold and fraction are independent
of both the boundary point and the preperiod.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

public lemma absorb (K : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 8 * K * (2:ℝ)^(k+n/2) ≤ 2^(k+n) := by
  obtain ⟨N,g⟩ := pow_unbounded_of_one_lt (8*K) (by norm_num : (1:ℝ) < 2)
  refine ⟨2*N,fun n l k ↦ ?_⟩
  have u := g.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show N ≤ n - n/2 by omega))
  calc
    _ ≤ (2:ℝ)^(n-n/2)*2^(k+n/2) := mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by rw [← pow_add,show n-n/2+(k+n/2) = k+n by omega]

public theorem many_near (h : a ∈ frontier M) (p : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∀ s : Finset ℂ,
      (∀ c ∈ ball a r, Exact k n c → c ∈ s) →
      (2:ℝ)^(k+n) ≤ K * (s.card:ℝ) := by
  obtain ⟨x,z,R,d,A,m,u,v⟩ := patch h p
  obtain ⟨K,b,w⟩ := u.count
  obtain ⟨N,y⟩ := absorb K
  refine ⟨2*K,by positivity,N+m,fun n l k s f ↦ ?_⟩
  have e := w (k+n-m) k (by omega)
  rw [Nat.sub_add_cancel (by omega)] at e
  let t := params (k+n) k ∩ (s ∪ old k n)
  have g := e t Finset.inter_subset_left (fun c hc j ↦ Finset.mem_inter.mpr
    ⟨j,Finset.mem_union.mpr ((dichotomy j).imp_left (f c (v hc)))⟩)
  have o : t.card ≤ s.card + 3 * 2^(k+n/2) :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (old_card _ _) _))
  have t₁ : (t.card:ℝ) ≤ s.card + 3 * (2:ℝ)^(k+n/2) := by exact_mod_cast o
  have t₂ := one_le_pow₀ (n:=k+n/2) (by norm_num : (1:ℝ) ≤ 2)
  have t₃ := mul_le_mul_of_nonneg_left (show (t.card:ℝ)+1 ≤ s.card + 4*(2:ℝ)^(k+n/2)
    by linarith) b.le
  linarith [y n (by omega) k]

public theorem many (p : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, ∀ z ∈ frontier M,
      ∀ s : Finset ℂ, (∀ c ∈ ball z r, Exact k n c → c ∈ s) →
      (2:ℝ)^(k+n) ≤ K * (s.card:ℝ) := by
  have cp : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  obtain ⟨s,b⟩ := (cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset).elim_finite_subcover
    (fun z : ↑(frontier M) ↦ ball z.val (r/2)) (fun _ ↦ isOpen_ball)
    (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos p)⟩)
  choose K g L w using fun z : ↑(frontier M) ↦ many_near z.property (half_pos p)
  have o : 0 ≤ ∑ x ∈ s, K x := Finset.sum_nonneg fun x _ ↦ (g x).le
  refine ⟨(∑ x ∈ s, K x)+1,by linarith,s.sup L,fun n l k z hz t f ↦ ?_⟩
  obtain ⟨x,hx,d⟩ := mem_iUnion₂.mp (b hz)
  have u : K x ≤ ∑ i ∈ s, K i := Finset.single_le_sum (fun i _ ↦ (g i).le) hx
  refine (w x n ((Finset.le_sup hx).trans l) k t ?_).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact fun c m ↦ f c (mem_ball.mpr (by
    linarith [dist_triangle_right c z x.val,mem_ball.mp m,mem_ball.mp d]))

open scoped Classical in
@[expose] public def row (k n : ℕ) : Finset ℂ :=
  (params (k+n) k).filter (Exact k n)

open scoped Classical in
public theorem mem_row : c ∈ row k n ↔ Exact k n c :=
  Finset.mem_filter.trans ⟨And.right,fun h ↦ ⟨h.1,h⟩⟩

open scoped Classical in
public theorem fraction (p : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ k : ℕ, ∀ z ∈ frontier M,
      (2:ℝ)^(k+n) ≤ K * (((row k n).filter (· ∈ ball z r)).card:ℝ) := by
  obtain ⟨K,u,N,g⟩ := many p
  exact ⟨K,u,eventually_atTop.mpr ⟨N,fun n l k z h ↦
    g n l k z h _ (fun c d e ↦ Finset.mem_filter.mpr ⟨mem_row.mpr e,d⟩)⟩⟩

public theorem plentiful (p : 0 < r) :
    ∀ᶠ n in atTop, ∀ k : ℕ, ∀ z ∈ frontier M, ∃ c ∈ ball z r, Exact k n c := by
  obtain ⟨K,u,N,g⟩ := many p
  refine eventually_atTop.mpr ⟨N,fun n l k z h ↦ ?_⟩
  by_contra! e
  have := g n l k z h ∅ (fun c d f ↦ (e c d f).elim)
  simp at this
  exact (show (0:ℝ) < 2^(k+n) by positivity).not_ge this

end
end MandelbrotArea.Periods.CenterCount
