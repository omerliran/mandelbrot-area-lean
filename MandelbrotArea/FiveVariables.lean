module

public import MandelbrotArea.TripleMultiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A positive reciprocal in five natural variables

Only the two scalar integer arguments t and L vary between
applications. The other five variables are ordinary nonnegative
lattice indices with no restrictions or extra multiplicities.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


public abbrev Five := (ℕ × ℕ) × Trio

@[expose] public def row (t L : ℤ) (u : ℕ × ℕ) (n : ℕ) :=
  strip u.1 163 * strip u.2 163 * delta t ((n:ℤ)+1-L*gap u)^2

@[expose] public def block (t L : ℤ) (x : Five) := row t L x.1 (size x.2)

public lemma row_pos (t L : ℤ) (u : ℕ × ℕ) (n : ℕ) : 0 < row t L u n :=
  mul_pos (mul_pos (strip_pos _ _) (strip_pos _ _)) (sq_pos_of_ne_zero (delta_ne _ _))

public lemma block_pos (t L : ℤ) (x : Five) : 0 < block t L x := row_pos _ _ _ _

private lemma section_sum (t L : ℤ) (u : ℕ × ℕ) :
    HasSum (fun w ↦ 1 / block t L (u,w)) ((∑' n, summand t L (u,n))/8) := by
  refine triples (f := fun n ↦ 1 / row t L u n) (fun _ ↦ (one_div_pos.mpr (row_pos _ _ _ _)).le) ?_
  have h := (hasSum_nat_add_iff' 1).mpr ((average t L).summable.prod_factor u).hasSum
  have z : summand t L (u,0) = 0 := by simp [summand,shifted,weight,y]
  rw [Finset.sum_range_one,z,sub_zero] at h
  refine (h.div_const 8).congr_fun ?_
  intro n
  simp only [row,summand,shifted,prob,mass,weight,y,Nat.cast_add,Nat.cast_one,Int.cast_add,
    Int.cast_natCast,Int.cast_one,div_eq_mul_inv,mul_inv]
  ring

public theorem block_sum (t L : ℤ) :
    HasSum (fun x ↦ 1 / block t L x) (pairedSum t L/8) :=
  PolynomialGrid.nonneg_product (fun _ ↦ (one_div_pos.mpr (block_pos _ _ _)).le)
    (section_sum t L) (((average t L).prod_fiberwise
      fun u ↦ ((average t L).summable.prod_factor u).hasSum).div_const 8)

@[expose] public def unit : ℝ := normal^2*π^2/128

public lemma unit_pos : 0 < unit := by
  have := normal_pos
  unfold unit
  positivity

public theorem on_zero : pairedSum 0 1 / 8 = 2*unit := by
  norm_num [pairedSum,basic,sqMass,unit]
  ring

public theorem off_zero {t : ℤ} (p : t ≠ 0) (L : ℤ) :
    pairedSum t L / 8 = unit * (1 + ((L:ℝ)^2-1)/(4*(t:ℝ)^2)) := by
  simp only [pairedSum,basic,sqMass,p,↓reduceIte,zero_add,unit]
  have a : (t:ℝ) ≠ 0 := by exact_mod_cast p
  field_simp
  ring

public theorem booster (r : ℤ) : pairedSum 1 (3*r) / 8 = 3*unit/4 * (3*(r:ℝ)^2+1) := by
  rw [off_zero (by norm_num)]
  push_cast
  ring

end
end MandelbrotArea.OrdinaryZeta
