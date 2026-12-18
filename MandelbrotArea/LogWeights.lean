module

public import MandelbrotArea.OrdinaryAreas
public import MandelbrotArea.ZetaObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Logarithmic moments before grouping equal integer values

This step permits us to use a different set of output heights
for every witness and every auxiliary tuple.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm
open PositiveZeta (OnLattice Z)

open PositiveZeta (fiber cost cost_unit)
variable {ι : Type} {q : MvPolynomial ι ℤ}

@[expose] public def logWeight (q : MvPolynomial ι ℤ) (k : ℕ) (x : ι → ℕ) :=
  Real.log (evalZ q x:ℝ)^k * coefficient q x

public lemma log_nonneg (h : OnLattice q) (k : ℕ) (x : ι → ℕ) :
    0 ≤ logWeight q k x :=
  mul_nonneg (pow_nonneg (Real.log_nonneg (h.lower x)) _)
    (one_div_nonneg.mpr (zero_le_one.trans (h.lower x)))

public lemma log_sum (h : OnLattice q) {k : ℕ} (s : Summable (cost q k 1)) :
    Summable (logWeight q k) := by
  have u : ∀ x, ∃! n, x ∈ fiber q n := by
    intro x
    exact ⟨PositiveZeta.value q x,rfl,fun _ e ↦ (show PositiveZeta.value q x = _ from e).symm⟩
  rw [summable_partition (log_nonneg h k) u]
  constructor
  · intro n
    let := (h.finite_fiber n).fintype
    exact (hasSum_fintype _).summable
  refine s.congr ?_
  intro n
  have e (x : fiber q n) : logWeight q k x = Real.log (n:ℝ)^k * (1/(n:ℝ)) := by
    have a : PositiveZeta.value q x = n := x.property
    rw [logWeight,coefficient,← h.value_eq,a]
    push_cast
    rfl
  simp_rw [e,tsum_const,Nat.card_coe_set_eq,nsmul_eq_mul,cost_unit]
  ring

public lemma block_ge (t L : ℤ) (x : Five) : 1 ≤ block t L x := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e⟩ := x
  let j := five t L (a:ℤ) b c d e
  have v : 0 < (j:ℝ) := by unfold j; rw [five_value]; exact block_pos _ _ _
  have m : 0 < j := by exact_mod_cast v
  rw [← five_value]
  exact_mod_cast (show 1 ≤ j by omega)

public lemma output_ge {b r : ℤ} (a : 0 < b) (v : 0 < r) (p : ℤ) (u : Ten) :
    (b:ℝ) ≤ output p b r u := by
  have l := gain_pos v
  have f := span_pos (mul_pos a l) l
  have g : b ≤ charge p (b*gain r) (gain r) := by
    have w := le_mul_of_one_le_right a.le (show 1 ≤ gain r by omega)
    unfold charge
    exact (show b ≤ 2*(b*gain r) by omega).trans (le_add_of_nonneg_right (by positivity))
  unfold output
  dsimp only
  refine (show (b:ℝ) ≤ (charge p (b*gain r) (gain r):ℤ) by exact_mod_cast g).trans ?_
  rw [mul_assoc]
  exact le_mul_of_one_le_right (by exact_mod_cast a.le.trans g)
    (one_le_mul_of_one_le_of_one_le (block_ge _ _ _) (block_ge _ _ _))

end
end MandelbrotArea.OrdinaryZeta
