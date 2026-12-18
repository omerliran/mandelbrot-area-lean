module

public import MandelbrotArea.PurePolynomial
public import MandelbrotArea.OrdinaryAreas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# One reciprocal polynomial series with adjustable normalization

The coefficient in front of 1 + S can be an arbitrary
positive integer multiple of the same universal constant.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.PureZeta
noncomputable section

open OrdinaryZeta PolynomialGrid MvPolynomial
variable {ι : Type} [Fintype ι] {J : ℤ}

open ArithmeticTerm (jump)
open PositiveZeta (Z OnLattice)
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ} {d : ℕ → ℕ}

public theorem combined (j : 0 < J) (a : HasSum (PolynomialGrid.weight p i) S) :
    HasSum (coefficient (polynomial J p i)) (unit^2 * J * (1+S)) := by
  rw [← split.symm.hasSum_iff]
  refine nonneg_product (fun u ↦ one_div_nonneg.mpr ?_) (each p i j)
    (((unit_mass ι).add a).mul_left _)
  change (0:ℝ) ≤ evalZ (polynomial J p i) (split.symm u)
  exact_mod_cast (show 0 ≤ evalZ (polynomial J p i) (split.symm u) from
    le_trans (by norm_num) (positive _ _ j _))

@[expose] public def P (J : ℤ) (D : Data d) := polynomial J D.p (.inl 2)

public theorem admissible (j : 0 < J) (D : Data d) (h : Summable (jump d)) :
    OnLattice (P J D) :=
  ⟨positive _ _ j,(combined j (weighted D.spec h.hasSum)).summable⟩

public theorem value (j : 0 < J) (D : Data d) (h : HasSum (jump d) S) :
    Z (P J D) 1 = ((unit^2 * J * (1+S):ℝ):ℂ) := by
  rw [PositiveZeta.at_one,P,(combined j (weighted D.spec h)).tsum_eq]

@[expose] public def factorJ : ℤ := (A:ℤ)^4

public lemma A_pos : 0 < (A:ℝ) :=
  one_div_pos.mp (normal_int ▸ normal_pos : (0:ℝ) < 1/(A:ℝ))

public lemma factor_pos : 0 < factorJ := by
  have t : 0 < (A:ℤ) := by exact_mod_cast A_pos
  unfold factorJ
  positivity

public lemma normalized : unit^2 * factorJ = π^4 / 16384 := by
  have u := A_pos
  rw [unit,normal_int,factorJ]
  push_cast
  field_simp
  ring

public theorem simple (D : Data d) (h : HasSum (jump d) (16384*S/π^4 - 1)) :
    Z (P factorJ D) 1 = (S:ℂ) := by
  rw [value factor_pos D h,normalized]
  congr 1
  have u := Real.pi_pos
  field_simp
  ring

end
end MandelbrotArea.PureZeta
