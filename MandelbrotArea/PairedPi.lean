module

public import MandelbrotArea.AreaIncrements
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One-sided approximations for pi

Pair consecutive terms of Leibniz's series. Adjacent partial sums
give a lower bound and an upper bound without any tests on real numbers.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open Finset

@[expose] public def divs (k : ℕ) : ℕ := (4*k+1)*(4*k+3)
@[expose] public def amount (k : ℕ) : ℝ := 8/(divs k:ℝ)
@[expose] public def totalPi (n : ℕ) : ℝ := ∑ k ∈ range n, amount k

public lemma divs_pos (k : ℕ) : 0 < divs k := by unfold divs; positivity

public lemma amount_eq (k : ℕ) :
    amount k = 4 / (4*(k:ℝ)+1) - 4 / (4*(k:ℝ)+3) := by
  rw [amount,divs]
  push_cast
  field_simp
  ring

public lemma paired (n : ℕ) :
    totalPi n = 4 * ∑ i ∈ range (2*n), (-1:ℝ)^i / (2*i+1) := by
  induction n with
  | zero => simp [totalPi]
  | succ n ih =>
    rw [totalPi,sum_range_succ,← totalPi,ih,amount_eq,Nat.mul_succ,sum_range_succ,
      sum_range_succ,pow_succ,pow_mul]
    push_cast
    rw [show (-1:ℝ)^2=1 by norm_num,one_pow,show 2*(2*(n:ℝ))+1=4*n+1 by ring,
      show 2*(2*(n:ℝ)+1)+1=4*n+3 by ring]
    ring

public theorem totalPi_limit : Tendsto totalPi atTop (𝓝 π) := by
  have t : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ show n ≤ 2*n by omega) tendsto_id
  simpa only [comp_def,← paired,show 4*(π/4)=π by ring] using
    (Real.tendsto_sum_pi_div_four.comp t).const_mul 4

@[expose] public def tailPi (n : ℕ) : ℝ := 4/(4*(n:ℝ)+1)

public theorem tailPi_limit : Tendsto tailPi atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4)))

public theorem enclose (n : ℕ) :
    totalPi n ≤ π ∧ π ≤ totalPi n + tailPi n := by
  have m : Monotone totalPi := monotone_nat_of_le_succ fun k ↦ by
    rw [totalPi,totalPi,sum_range_succ]
    exact le_add_of_nonneg_right (by unfold amount; positivity)
  have a : Antitone (fun j ↦ totalPi j + tailPi j) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    simp only [totalPi,tailPi,sum_range_succ,amount_eq,Nat.cast_succ]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (by positivity : 0 < 4*(k:ℝ)+3) (by linarith : 4*(k:ℝ)+3 ≤ 4*(k+1)+1)]
  have e := totalPi_limit.add tailPi_limit
  rw [add_zero] at e
  exact ⟨m.ge_of_tendsto totalPi_limit _,a.le_of_tendsto e _⟩

end
end MandelbrotArea.PureZeta
