module

public import MandelbrotArea.QuarticReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Placing a base-four series at the powers of four
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

@[expose] public def location (i : ℕ) := 4^(i+1)-1

public lemma location_succ (i : ℕ) : location i + 1 = 4^(i+1) :=
  Nat.sub_add_cancel (show 0 < (4:ℕ)^(i+1) by positivity)

public lemma location_injective : Injective location := by
  intro i j h
  have y : (4:ℕ)^(i+1) = 4^(j+1) := by rw [← location_succ,← location_succ,h]
  exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective y)

public lemma index_lt (i : ℕ) : i < location i + 1 := by
  rw [location_succ]
  exact (Nat.lt_two_pow_self (n:=i)).trans_le
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ i)))

@[expose] public def index (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), j * truth (4^(j+1) = n+1)

public lemma index_location (i : ℕ) : index (location i) = i := by
  unfold index
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (index_lt i))]
  · simp [location_succ,truth]
  · intro j _ e
    have k : 4^(j+1) ≠ location i+1 := by
      intro h
      exact e (location_injective (Nat.succ.inj ((location_succ _).trans h)))
    simp [truth,k]

@[expose] public def index_term : Term index := by
  have a := Pack.scalar (Term.const 1) (Term.input.add (.const 1))
  refine (a.sum (fun n _ j ↦ j * truth (4^(j+1) = n+1)) ?_).single
  intro D e p
  have i := Pack.columns e p a.len
  exact i.mul ((((i.add (Pack.const i.len 1)).pow 4).eq (a.duplicate e p)).pack)

@[expose] public def spike (f : ℕ → ℕ) (n : ℕ) :=
  f (index n) * truth (4^(index n+1) = n+1)

@[expose] public def spike_term (w : Term f) : Term (spike f) := by
  have i := Pack.scalar (Term.const 1) (index_term.add (.const 1))
  have a := Pack.scalar (Term.const 1) (Term.input.add (.const 1))
  exact (w.comp index_term).mul (((i.pow 4).eq a).pack.single)

public lemma spike_hit (f : ℕ → ℕ) (i : ℕ) : spike f (location i) = f i := by
  simp [spike,index_location,location_succ,truth]

public lemma spike_miss (f : ℕ → ℕ) (h : n ∉ Set.range location) : spike f n = 0 := by
  have e : 4^(index n+1) ≠ n+1 := by
    intro l
    exact h ⟨index n,Nat.succ.inj ((location_succ _).trans l)⟩
  simp [spike,truth,e]

public lemma spike_sum (h : HasSum (jump f) a) :
    HasSum (fun n ↦ (spike f n:ℝ) / ((n:ℝ)+1)) a := by
  apply (location_injective.hasSum_iff (fun n k ↦ by simp [spike_miss f k])).mp
  refine h.congr_fun fun i ↦ ?_
  simp only [Function.comp_apply,spike_hit,ArithmeticTerm.jump]
  congr 1
  exact_mod_cast location_succ i

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
