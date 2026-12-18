module

public import MandelbrotArea.PairedPi
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integer meshes enclosing pi

Both numerators are computed with natural arithmetic. One unit per
term pays for rounding. The last unit pays for the tail bound.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section


open ArithmeticTerm Finset

@[expose] public def lowerPi (n : ℕ) := ∑ i ∈ range n, 8*4^n / divs i
@[expose] public def upperPi (n : ℕ) := lowerPi n + n + (4*4^n/(4*n+1) + 1)

public lemma floors (a : ℕ) {b : ℕ} (l : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have v : (0:ℝ) < b := by exact_mod_cast l
  rw [le_div_iff₀ v,div_le_iff₀ v,mul_comm _ (b:ℝ),mul_comm _ (b:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le a b
  · exact_mod_cast (Nat.lt_mul_div_succ a l).le

public lemma approx_low (n : ℕ) :
    (lowerPi n:ℝ) ≤ totalPi n * 4^n ∧ totalPi n * 4^n ≤ (lowerPi n:ℝ)+n := by
  have s (k : ℕ) := floors (8*4^n) (divs_pos k)
  have e (k : ℕ) : amount k * 4^n = ((8*4^n:ℕ):ℝ)/divs k := by
    unfold amount
    push_cast
    ring
  rw [lowerPi,Nat.cast_sum,totalPi,sum_mul]
  simp_rw [e]
  refine ⟨sum_le_sum (fun k _ ↦ (s k).1),?_⟩
  apply (sum_le_sum (s := range n) (fun k _ ↦ (s k).2)).trans
  simp [sum_add_distrib]

public lemma approx_tail (n : ℕ) :
    tailPi n * 4^n ≤ ((4*4^n/(4*n+1):ℕ):ℝ)+1 ∧
    ((4*4^n/(4*n+1):ℕ):ℝ) ≤ tailPi n * 4^n := by
  have e : tailPi n * 4^n = ((4*4^n:ℕ):ℝ)/((4*n+1:ℕ):ℝ) := by
    unfold tailPi
    push_cast
    ring
  rw [e]
  exact (floors _ (by positivity)).symm

public lemma encloses (n : ℕ) : mass lowerPi n ≤ π ∧ π ≤ mass upperPi n := by
  have a := mul_le_mul_of_nonneg_right (enclose n).1 (by positivity : 0 ≤ (4:ℝ)^n)
  have b := mul_le_mul_of_nonneg_right (enclose n).2 (by positivity : 0 ≤ (4:ℝ)^n)
  rw [mass,mass,div_le_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  rw [upperPi,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨(approx_low n).1.trans a,by linarith [(approx_low n).2,(approx_tail n).1]⟩

public lemma unit_zero : Tendsto (fun n : ℕ ↦ 1/(4:ℝ)^n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 4)

public lemma loss_zero : Tendsto (fun n : ℕ ↦ (n:ℝ)/4^n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 4)

public theorem low_limit : Tendsto (mass lowerPi) atTop (𝓝 π) := by
  have x := totalPi_limit.sub loss_zero
  rw [sub_zero] at x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le x tendsto_const_nhds ?_ (fun n ↦ (encloses n).1)
  intro n
  rw [mass,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  exact (approx_low n).2

public theorem high_limit : Tendsto (mass upperPi) atTop (𝓝 π) := by
  have x := ((low_limit.add loss_zero).add tailPi_limit).add unit_zero
  simp only [add_zero] at x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds x (fun n ↦ (encloses n).2) ?_
  intro n
  have y := (approx_tail n).2
  simp only [mass,upperPi,Nat.cast_add,Nat.cast_one]
  rw [div_le_iff₀ (by positivity)]
  simp only [add_mul,div_mul_cancel₀ _ (by positivity : (4:ℝ)^n ≠ 0)]
  linarith

end
end MandelbrotArea.PureZeta
