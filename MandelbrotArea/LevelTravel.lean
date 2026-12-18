module

public import MandelbrotArea.RecenteredOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Coverage from actual quadratic-like returns

One may select any increasing subsequence. No nesting, real
symmetry, gap to lower periods or separation between the little
filled sets is required.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {c : ℂ} {n : ℕ} {d K : ℝ}

/-- The numerical tests at a level concern the canonical preimage
of zero in the first image of the source. -/
@[expose] public def Verified (c : ℂ) (n : ℕ) (d : ℝ) : Prop :=
  ∃ U V φ ψ, QuadraticLike ((quad c)^[n+1]) U V ∧
    0 ∈ filled ((quad c)^[n+1]) U ∧ Charts c n U V φ ψ ∧
    d ≤ 1-‖inclusion φ ψ 0‖ ∧ partialSum c (landing c n U φ ψ) n ≠ 0 ∧
    64*sumCost c (landing c n U φ ψ) n (8/d^2) ≤ 1

public lemma Verified.valid (h : Verified c n d) : HasReturn c n := by
  obtain ⟨U,V,_,_,u,a,_⟩ := h
  exact ⟨U,V,u,a⟩

public theorem Verified.center (h : Verified c n d) (y : 0 < d) (e : critical n c ≠ 0) :
    ∃ C : ↑components, Periods.period C = n+1 ∧ score c C*d^16 ≤ 49152^2 := by
  obtain ⟨U,V,φ,ψ,u,a,f,l,v,k⟩ := h
  have s : U ⊆ V := subset_closure.trans u.inside
  obtain ⟨C,t,w⟩ := local_test f s e y l v k
  refine ⟨C,t,(mul_le_mul_of_nonneg_right w (pow_nonneg y.le 16)).trans ?_⟩
  have m : phaseValue c n (landing c n U φ ψ)*d^8 ≤ 4096 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y.le l 8) (by unfold phaseValue; positivity)).trans
      (eighth f s a u.compact)
  linarith [pow_le_pow_left₀ (by unfold phaseValue; positivity) m 2]

public theorem level_coverage {q : ℕ → ℕ} (i : StrictMono q)
    (p : 0 < K) (b : ∀ j : ℕ, ∃ x : ℝ, 0 < x ∧ K ≤ x^16*((j:ℝ)+1) ∧ Verified c (q j) x) :
    InfiniteReturns c ∧ c ∈ exceptional ∧ Ample c := by
  choose f hf g v using b
  have a : InfiniteReturns c := frequently_atTop.mpr fun j ↦ ⟨q j,i.id_le j,(v j).valid⟩
  choose C t w using fun j ↦ (v j).center (hf j) (a.no_center _)
  have m : Injective C := fun _ _ e ↦ i.injective
    (Nat.succ.inj ((t _).symm.trans ((congrArg Periods.period e).trans (t _))))
  refine ⟨a,a.exceptional_mem,ample_of_scores C m (show 0 < 49152^2 / K by positivity) ?_⟩
  intro j
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  exact (mul_le_mul_of_nonneg_left (g j) (by unfold score; positivity)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w j) (by positivity))

public theorem frequent (p : 0 < d) (h : ∃ᶠ n in atTop, Verified c n d) :
    InfiniteReturns c ∧ c ∈ exceptional ∧ Ample c := by
  obtain ⟨q,i,b⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  exact level_coverage i (pow_pos p 16) fun j ↦
    ⟨d,p,le_mul_of_one_le_right (by positivity) (by simp),b j⟩

end
end MandelbrotArea.Rigidity.Moving
