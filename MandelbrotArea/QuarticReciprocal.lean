module

public import MandelbrotArea.QuarticBasel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact evaluation of one quartic Dirichlet series at a positive integer
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

open MvPolynomial

@[expose] public def entry (P : MvPolynomial (Fin D) ℤ) (x : Fin D → ℕ) : ℝ :=
  (1:ℝ)/(evalZ P x:ℝ)^(power D)

public lemma level_value (D n : ℕ) (f : ℕ → ℕ) :
    (multiplicity D f n:ℝ) * (1/((n:ℝ)+1)^power D) =
      1/((n:ℝ)+1)^2 + (spike f n:ℝ)/((n:ℝ)+1) := by
  simp only [multiplicity,power,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,
    pow_add,pow_one]
  field_simp

public theorem has_entries (p : Term f) (h : HasSum (ArithmeticTerm.jump f) a) :
    HasSum (entry (D:=arity p) (poly p)) (π^2/6 + a) := by
  let g (n : ℕ) : ℂ := ((1:ℝ)/(n:ℝ)^power (arity p) : ℝ)
  have c : HasSum (fun n ↦ (multiplicity (arity p) f n:ℂ) * g (n+1)) ((π^2/6+a:ℝ):ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (basel.add (spike_sum h))).congr_fun ?_
    intro n
    rw [← level_value (arity p) n f]
    simp only [g,Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_add,Nat.cast_one]
  apply Complex.hasSum_ofReal.mp
  refine ((levels p g).mpr c).congr_fun fun x ↦ ?_
  unfold g entry
  have b : ((evalZ (poly p) x).toNat:ℝ) = (evalZ (poly p) x:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (positive p x).le
  rw [b]
  rfl

@[expose] public def program (p : MapsRows f) := extra_term (adjust_map p)

public theorem sum (p : MapsRows f) (h : Below f a) (e : π^2/6 < a) :
    HasSum (entry (D:=arity (program p)) (poly (program p))) a := by
  have y := adjusted h e
  simpa using has_entries (program p) (increments y.limit y.bound)

public lemma budget_lt : π^2/6 < 2 := by
  nlinarith only [Real.pi_lt_d2,Real.pi_pos]

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
