module

public import MandelbrotArea.BestCounts
public import MandelbrotArea.Count
public import MandelbrotArea.ComponentMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative increments of the certified areas

The best value up to each step has the same limit as the original
sequence. Clearing the denominators gives summable nonnegative
integer multiples of the corresponding mesh area.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

open Periods

@[expose] public def mass (f : ℕ → ℕ) (n : ℕ) := (f n : ℝ) / 4^n
@[expose] public def jump (d : ℕ → ℕ) (n : ℕ) := (d n : ℝ) / 4^(n+1)

public lemma attained (f : ℕ → ℕ) {n : ℕ} (p : 0 < n) :
    ∃ j < n, mass (best f) n = mass f j := by
  obtain ⟨j,h,e⟩ := (Finset.range n).exists_mem_eq_sup
    (Finset.nonempty_range_iff.mpr p.ne') (fun j ↦ f j * 4^(n-j))
  have l := Finset.mem_range.mp h
  refine ⟨j,l,?_⟩
  rw [mass,mass,best,e]
  push_cast
  rw [show (4:ℝ)^n = 4^(n-j) * 4^j by rw [← pow_add,Nat.sub_add_cancel l.le]]
  field_simp

private lemma improving (f : ℕ → ℕ) (n : ℕ) : mass f n ≤ mass (best f) (n+1) := by
  have u := Finset.le_sup (f := fun j ↦ f j * 4^(n+1-j))
    (Finset.mem_range.mpr (Nat.lt_succ_self n))
  change f n * 4^(n+1-n) ≤ best f (n+1) at u
  have x : (f n : ℝ) * 4 ≤ best f (n+1) := by
    rw [show n+1-n=1 by omega,pow_one] at u
    exact_mod_cast u
  rw [mass,mass,pow_succ]
  field_simp
  linarith

public lemma best_limit {f : ℕ → ℕ} {S : ℝ} (a : Tendsto (mass f) atTop (𝓝 S))
    (b : ∀ n, mass f n ≤ S) : Tendsto (mass (best f)) atTop (𝓝 S) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds (improving f) ?_
  intro n
  obtain ⟨j,_,e⟩ := attained f (Nat.succ_pos n)
  exact e.trans_le (b j)

public lemma increments {f : ℕ → ℕ} {S : ℝ} (a : Tendsto (mass f) atTop (𝓝 S))
    (b : ∀ n, mass f n ≤ S) : HasSum (jump (extra f)) S := by
  have e (i : ℕ) : jump (extra f) i = mass (best f) (i+1) - mass (best f) i := by
    rw [jump,extra,Nat.cast_sub (best_step f i),mass,mass]
    push_cast
    rw [pow_succ]
    field_simp
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by unfold jump; positivity)]
  simp_rw [e,Finset.sum_range_sub]
  have v : mass (best f) 0 = 0 := by simp [mass]
  simp only [v,sub_zero]
  exact best_limit a b

public lemma grid_mass_cast (n : ℕ) (a : ℕ) :
    (↑((a:ℚ)*Grid.halfPower n ^ 2):ℝ) = (a:ℝ)/4^n := by
  unfold Grid.halfPower
  push_cast
  rw [← pow_mul,mul_comm n 2,pow_mul]
  norm_num [div_pow,div_eq_mul_inv]

public theorem inside_sum : HasSum (jump gainInside) (volume.real attracting) := by
  have e : (fun n ↦ (Grid.inside n:ℝ)) = mass (fun n ↦ (Grid.selected n).card) :=
    funext fun n ↦ grid_mass_cast n _
  have l := Grid.inside_limit
  have h := Grid.inside_le
  rw [e,Grid.sum_area] at l
  apply increments l
  intro n
  rw [← e]
  have t := h n
  rw [Grid.sum_area] at t
  exact t

public theorem outside_sum : HasSum (jump gainOutside) (36 - volume.real M) := by
  have e : (fun n ↦ (Grid.outside n:ℝ)) = mass (fun n ↦ (Grid.escaped n).card) :=
    funext fun n ↦ grid_mass_cast n _
  have l := Grid.outside_limit
  rw [e] at l
  apply increments l
  intro n
  rw [← e]
  exact Grid.outside_le n

end
end MandelbrotArea.ArithmeticTerm
