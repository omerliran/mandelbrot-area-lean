module

public import MandelbrotArea.QuarticReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rational neighboring quotients and convergence on the closed polydisk
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

open MvPolynomial

/-- This class uses an arbitrary positive quartic on the nonnegative lattice.
It is a subclass of multivariate Horn series in the rational-quotient sense. -/
public structure Data where
  d : ℕ
  P : MvPolynomial (Fin d) ℤ
  quartic : P.totalDegree ≤ 4
  pos : ∀ x, 0 < evalZ P x
  finite : Summable (entry P)

@[expose] public def make (p : MapsRows f) (h : Below f a) (e : π^2/6 < a) : Data where
  d := arity (program p)
  P := poly (program p)
  quartic := small _
  pos := positive _
  finite := (sum p h e).summable

namespace Data

variable (A : Data)

@[expose] public def term (z : Fin A.d → ℂ) (x : Fin A.d → ℕ) :=
  (entry A.P x:ℂ) * ∏ i, (z i)^(x i)

@[expose] public def H (z : Fin A.d → ℂ) := ∑' x, A.term z x

public lemma entry_pos (x : Fin A.d → ℕ) : 0 < entry A.P x := by
  have h : 0 < (evalZ A.P x:ℝ) := by exact_mod_cast A.pos x
  unfold entry
  positivity

public lemma majorant (z : Fin A.d → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) (x : Fin A.d → ℕ) :
    ‖A.term z x‖ ≤ entry A.P x := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (A.entry_pos x),norm_prod]
  apply mul_le_of_le_one_right (A.entry_pos x).le
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
    fun i _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h i)

public theorem absolute (z : Fin A.d → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) :
    Summable (fun x ↦ ‖A.term z x‖) :=
  (A.finite.of_norm_bounded (A.majorant z h)).norm

public theorem value (z : Fin A.d → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) :
    HasSum (A.term z) (A.H z) := (A.absolute z h).of_norm.hasSum

@[expose] public def step (i : Fin A.d) (x : Fin A.d → ℕ) (j : Fin A.d) :=
  x j + if j=i then 1 else 0

@[expose] public def translate (i : Fin A.d) : MvPolynomial (Fin A.d) ℤ :=
  bind₁ (fun j ↦ X j + if j=i then 1 else 0) A.P

public lemma shifted (i : Fin A.d) (x : Fin A.d → ℕ) :
    evalZ (A.translate i) x = evalZ A.P (A.step i x) := by
  have e := aeval_bind₁ (fun j ↦ (x j : ℤ))
    (fun j ↦ (X j : MvPolynomial (Fin A.d) ℤ) + if j=i then 1 else 0) A.P
  have k : (fun j ↦ aeval (fun j ↦ (x j:ℤ))
      ((X j : MvPolynomial (Fin A.d) ℤ) + if j=i then 1 else 0)) =
      fun j ↦ (A.step i x j:ℤ) := by
    ext j
    by_cases h : j=i <;> simp [step,h]
  rw [k] at e
  exact e

public theorem quotient (i : Fin A.d) (x : Fin A.d → ℕ) :
    entry A.P (A.step i x) / entry A.P x =
      ((evalZ A.P x:ℝ)/(evalZ (A.translate i) x:ℝ))^(power A.d) := by
  rw [shifted,entry,entry,div_pow,one_div,one_div,inv_div_inv]

end Data

public lemma make_value (p : MapsRows f) (h : Below f a) (e : π^2/6 < a) :
    (make p h e).H 1 = (a:ℂ) := by
  unfold Data.H
  refine HasSum.tsum_eq ?_
  refine (Complex.hasSum_ofReal.mpr (sum p h e)).congr_fun fun x ↦ ?_
  change _ * (∏ i, (1:ℂ)^(x i)) = _
  simp
  rfl

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
