module

public import MandelbrotArea.AutomaticLevels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Expansion outside the little filled sets and on short cycles

The complement of all translates in a level is connected. Inverse
derivatives consequently decay off this union. On the union, a cycle
shorter than the level forces a repelling contact. Together this proves
repulsion of every short cycle, for arbitrary complex parameters.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Expansion NeutralCycle

@[expose] public def tower (c : ℂ) (q : ℕ) (U : Set ℂ) :=
  {x | ∃ i < q, x ∈ tile c q U i}

public lemma family_tower (s : Level c q U V) :
    Family (Julia.body c) (tower c q U) := by
  have e (n : ℕ) (p : 0 < n) (l : n ≤ q) :
      Family (Julia.body c) {x | ∃ i < n, x ∈ tile c q U i} := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases a : n = 0
      · subst n
        have d : {x | ∃ i < 0+1, x ∈ tile c q U i} = tile c q U 0 := by
          ext z
          simp
        rw [d]
        exact tile_family s (Nat.zero_le q)
      have j : {x | ∃ i < n+1, x ∈ tile c q U i} =
          {x | ∃ i < n, x ∈ tile c q U i} ∪ tile c q U n := by
        ext z
        constructor
        · rintro ⟨i,y,b⟩
          rcases (show i ≤ n by omega).eq_or_lt with rfl|k
          · exact .inr b
          exact .inl ⟨_,k,b⟩
        rintro (⟨i,y,b⟩|b)
        · exact ⟨_,by omega,b⟩
        exact ⟨n,by omega,b⟩
      rw [j]
      exact (ih (by omega) (by omega)).union (tile_family s (by omega))
  exact e _ s.pos le_rfl

public theorem zone (s : Level c q U V) : Region c (tower c q U) := by
  have t := family_tower s
  refine ⟨t.finite.isClosed,exterior t.finite (t.full (body_full c)),fun i ↦ ?_,fun z ↦ ?_⟩
  · rw [← zero_start]
    exact ⟨_,Nat.mod_lt _ s.pos,s.visit _⟩
  have b : ‖(5:ℂ)‖ ≤ 2 := t.sub z 0
  norm_num at b

public lemma param (s : Level c q U V) : c ∈ M :=
  ⟨2,Tip.level_bound s s.critical⟩

public lemma large_period (d : Large c x) (p : 0 < i) (e : point c x i = x) :
    1 < ‖mulAt c x i‖ := by
  obtain ⟨n,v⟩ := eventually_atTop.1 (d 1 zero_lt_one)
  have j := v (i*n) (Nat.le_mul_of_pos_left n p) x (by
    rw [iterate_mul]
    exact iterate_fixed e n)
  rw [weight_pow e,norm_pow] at j
  exact lt_of_not_ge fun w ↦ j.not_ge (pow_le_one₀ (norm_nonneg _) w)

public lemma return_contact (s : Level c q U V) (d : x ∈ filled ((quad c)^[q]) U)
    (p : 0 < i) (l : i < q) (e : point c x i = x) : 1 < ‖mulAt c x i‖ := by
  obtain ⟨_,a,b⟩ := contact s.restriction s.critical p l (x:=x) ⟨d,_,d,e⟩
  rw [(state c x q).2.deriv] at b
  change 1 < ‖mulAt c x q‖ at b
  have g := one_lt_pow₀ b p.ne'
  rw [← norm_pow,← weight_pow (show point c x q = x from a),Nat.mul_comm,
    weight_pow e,norm_pow] at g
  exact lt_of_not_ge fun w ↦ g.not_ge (pow_le_one₀ (norm_nonneg _) w)

public theorem short (s : Level c q U V) (p : 0 < i) (l : i < q)
    (e : point c x i = x) : 1 < ‖mulAt c x i‖ := by
  by_cases a : x ∈ tower c q U
  · obtain ⟨j,v,y,m,rfl⟩ := a
    have h : point c ((quad c)^[j] y) (q-j) ∈ filled ((quad c)^[q]) U := by
      rw [point,← iterate_add_apply,Nat.sub_add_cancel v.le]
      exact return_step m
    rw [← weight_turn p e (q-j)]
    exact return_contact s h p l ((show IsPeriodicPt (quad c) i _ from e).apply_iterate _).eq
  exact large_period ((zone s).large (param s) a) p e

public theorem all_repelling (s : InfiniteReturns c) (p : 0 < i)
    (e : point c x i = x) : 1 < ‖mulAt c x i‖ := by
  obtain ⟨q,l,U,V,d⟩ := frequently_atTop.mp (infinite_iff.mp s) (i+1)
  exact short d p l e

end
end MandelbrotArea.Periods.Renorm.Envelope
