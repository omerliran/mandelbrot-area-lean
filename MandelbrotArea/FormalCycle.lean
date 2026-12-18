module

public import MandelbrotArea.FormalTrace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Contribution of one cycle to the formal logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

@[expose] public def remove (q : ℕ) (w : ℂ) : PowerSeries ℂ := 1 - X^q * C w⁻¹

public lemma remove_constant (p : 0 < q) (w : ℂ) : constantCoeff (remove q w) = 1 := by
  simp [remove,zero_pow p.ne']

public lemma remove_low (F : PowerSeries ℂ) (w : ℂ) (l : i < q) :
    cf i (F * remove q w) = cf i F := by
  rw [remove,mul_sub,mul_one,map_sub,← mul_assoc,coeff_mul_C,coeff_mul_X_pow',ite_eq_right l.not_ge,
    zero_mul,sub_zero]

public lemma remove_step (F : PowerSeries ℂ) (w : ℂ) (q i : ℕ) :
    cf (i+q) (F * remove q w) = cf (i+q) F - cf i F / w := by
  rw [remove,mul_sub,mul_one,map_sub,← mul_assoc,coeff_mul_C,coeff_mul_X_pow,div_eq_mul_inv]

public lemma contribution_low (w : ℂ) (l : i < q) :
    cf i (logEuler (remove q w)) = 0 := by
  have h := remove_constant (Nat.zero_le i |>.trans_lt l) w
  rw [← remove_low _ w l,euler_eq (h.symm ▸ one_ne_zero),euler_coeff]
  have t := remove_low 1 w l
  rw [one_mul] at t
  rw [t,coeff_one]
  split <;> simp_all

public lemma contribution_step (p : 0 < q) (w : ℂ) (i : ℕ) :
    cf (i+q) (logEuler (remove q w)) =
      cf i (logEuler (remove q w)) / w - if i = 0 then (q:ℂ)/w else 0 := by
  have h := remove_constant p w
  have b := remove_step (logEuler (remove q w)) w q i
  rw [euler_eq (by rw [h]; exact one_ne_zero),euler_coeff] at b
  have t := remove_step 1 w q i
  rw [one_mul,coeff_one,ite_eq_right (by omega),coeff_one] at t
  rw [t] at b
  by_cases l : i=0
  · subst i
    rw [ite_eq_left rfl,zero_add] at b ⊢
    simp only [div_eq_mul_inv] at b ⊢
    linear_combination -b
  rw [ite_eq_right l] at b ⊢
  simp only [zero_div,sub_zero,mul_zero] at b ⊢
  exact sub_eq_zero.mp b.symm

public lemma contribution (p : 0 < q) (w : ℂ) (k : ℕ) :
    cf (q*(k+1)) (logEuler (remove q w)) = -(q:ℂ) / w^(k+1) := by
  induction k with
  | zero =>
    have t := contribution_step p w 0
    rw [contribution_low w p] at t
    simpa [neg_div] using t
  | succ k ih =>
    rw [Nat.mul_succ,contribution_step p,ite_eq_right (by positivity),ih,sub_zero,pow_succ _ (k+1)]
    ring

public lemma skips (p : 0 < q) (w : ℂ) (l : ¬ q ∣ i) :
    cf i (logEuler (remove q w)) = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge i q with t|t
    · exact contribution_low w t
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    have u : ¬q ∣ j := fun b ↦ l (dvd_add dvd_rfl b)
    have v : j ≠ 0 := fun b ↦ u (b ▸ dvd_zero q)
    have a := ih j (by omega) u
    rw [Nat.add_comm,contribution_step p,ite_eq_right v,a,zero_div,sub_zero]

end
end MandelbrotArea.Periods.Susceptibility
