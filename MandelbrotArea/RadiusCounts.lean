module

public import MandelbrotArea.ExactHausdorff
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
# Recovering the inradius after erasing a small fraction of a row

We allow every center, even one belonging to the row being sampled.
The center itself is always erased. All error bounds here are additive.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open ReturnRatio

public lemma plentiful_after (p : 0 < r) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ k : ℕ,
      ∀ s : Finset ℂ, (s.card:ℝ) ≤ β*2^(k+n) → ∀ z ∈ frontier M,
        ∀ a : ℂ, ∃ c ∈ ball z r, Exact k n c ∧ c ∉ s ∧ c ≠ a := by
  obtain ⟨K,u,N,g⟩ := many p
  obtain ⟨L,v⟩ := pow_unbounded_of_one_lt (2*K) (by norm_num : (1:ℝ) < 2)
  refine ⟨1/(2*K),by positivity,eventually_atTop.mpr ⟨N+L,fun n l k s e z h a ↦ ?_⟩⟩
  by_contra! m
  have w : (2:ℝ)^(k+n) ≤ K * ((insert a s).card:ℝ) := by
    apply g n (by omega) k z h
    intro c d t
    by_cases x : c ∈ s
    · exact Finset.mem_insert_of_mem x
    · exact Finset.mem_insert.mpr (Or.inl (m c d t x))
  have b : ((insert a s).card:ℝ) ≤ s.card+1 := by exact_mod_cast Finset.card_insert_le a s
  have d := v.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show L ≤ k+n by omega))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at e
  linarith [mul_le_mul_of_nonneg_left b u.le]

open scoped Classical in
@[expose] public def samples (b : ↑centers) (k n : ℕ) (s : Finset ℂ) :=
  (row k n \ s).erase b.val

public lemma outside (b : ↑centers) {s : Finset ℂ} (h : c ∈ samples b k n s) :
    c ∉ (componentOf b).val := by
  obtain ⟨u,e⟩ := Finset.mem_erase.mp h
  have w := mem_row.mp (Finset.mem_sdiff.mp e).1
  intro m
  rcases Nat.eq_zero_or_pos k with p|p
  · subst k
    obtain ⟨a,rfl,_⟩ := center_iff.mp w
    exact u (congrArg Subtype.val (show a = b from center_bijection.injective
      (Subtype.ext (connectedComponentIn_eq m).symm)))
  exact (w.exceptional p).2.2 (connectedComponentIn_subset _ b.val m)

public theorem estimate (p : 0 < r) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ k : ℕ,
      ∀ s : Finset ℂ, (s.card:ℝ) ≤ β*2^(k+n) → ∀ b : ↑centers,
        (samples b k n s).Nonempty ∧
        inradius b ≤ infDist b.val (samples b k n s : Set ℂ) ∧
        infDist b.val (samples b k n s : Set ℂ) < inradius b + r := by
  obtain ⟨β,u,t⟩ := plentiful_after p
  refine ⟨β,u,?_⟩
  filter_upwards [t] with n hn k s v b
  obtain ⟨z,hz,w⟩ := nearest b
  obtain ⟨c,m,e,f,l⟩ := hn k s v z hz b
  have h : c ∈ (samples b k n s : Set ℂ) :=
    Finset.mem_erase.mpr ⟨l,Finset.mem_sdiff.mpr ⟨mem_row.mpr e,f⟩⟩
  refine ⟨⟨c,h⟩,(le_infDist ⟨c,h⟩).mpr (fun _ y ↦ disk_le b ball_infDist_compl_subset
    (outside b y)),(infDist_le_dist_of_mem h).trans_lt ?_⟩
  linarith [dist_triangle_right b.val c z,mem_ball.mp m]

end
end MandelbrotArea.Periods.CenterCount
