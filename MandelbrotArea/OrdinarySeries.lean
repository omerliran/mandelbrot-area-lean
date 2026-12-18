module

public import MandelbrotArea.OrdinaryPolynomial
public import MandelbrotArea.PolynomialZeta
public import MandelbrotArea.ExplicitValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A single positive Dirichlet series for either grid limit

The correction is one third of the product of the standard
zeta values at two. No analytic continuation is used at one.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.OrdinaryZeta
noncomputable section


open MvPolynomial PolynomialGrid ArithmeticTerm
open PositiveZeta (OnLattice Z)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {p : MvPolynomial ι ℤ} {i : ι} {S : ℝ}

@[expose] public def offset (n : ℕ) : ℝ := (π^2/6)^n/3

public theorem sum (h : HasSum (PolynomialGrid.weight p i) S) (v : Supported p i) :
    HasSum (coefficient (poly p i)) (scale * (offset (Fintype.card ι)+S)) := by
  rw [← split.symm.hasSum_iff]
  refine nonneg_product (fun u ↦ one_div_nonneg.mpr ?_) (row_sum p i)
    ((((HeightZeta.volume_mass ι).div_const 3).add (square_sum h v)).mul_left _)
  change (0:ℝ) ≤ evalZ (poly p i) (split.symm u)
  exact_mod_cast (show 0 ≤ evalZ (poly p i) (split.symm u) from
    le_trans (by norm_num) (positive _ _ _))

public theorem valid (h : Summable (PolynomialGrid.weight p i)) (v : Supported p i) :
    OnLattice (poly p i) := ⟨positive p i,(sum h.hasSum v).summable⟩

variable {d : ℕ → ℕ} (D : Data d)

@[expose] public def P := poly D.p (.inl 2)
@[expose] public def dim := Fintype.card (Fin 3 ⊕ Fin D.m)
@[expose] public def value : ℝ := (Z (P D) 1).re / scale - offset (dim D)

public theorem evaluate (h : HasSum (jump d) S) :
    Z (P D) 1 = ((scale * (offset (dim D)+S):ℝ):ℂ) := by
  rw [PositiveZeta.at_one,P,(sum (weighted D.spec h) (supported D.spec)).tsum_eq]
  rfl

public theorem value_eq (h : HasSum (jump d) S) : value D = S := by
  rw [value,evaluate D h,Complex.ofReal_re,mul_div_cancel_left₀ _ scale_pos.ne',add_sub_cancel_left]

public theorem convergent (h : Summable (jump d)) : OnLattice (P D) :=
  valid (weighted D.spec h.hasSum).summable (supported D.spec)

public theorem explicit_scale : scale = 3 * normal^4 * π^4 / 65536 := by
  unfold scale unit
  ring

end
end MandelbrotArea.OrdinaryZeta
