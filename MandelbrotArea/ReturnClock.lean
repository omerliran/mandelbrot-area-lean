module

public import MandelbrotArea.DefectScales
public import MandelbrotArea.CloseReturns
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A lower bound on the time between small returns

Two small iterates force a shorter attracting cycle unless their time
difference is large. The initial visit to zero can be used as well.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

public lemma capture_pair (h : a ∈ M) (x : ℂ)
    (l : ‖x‖ ≤ 1/(16*6^m)) (u : ‖(quad a)^[m+1] x‖ ≤ 1/(16*6^m)) :
    a ∈ test (m+1) := by
  let R := 1/(4*(6:ℝ)^m)
  have p : 0 < R := by unfold R; positivity
  have t : (1:ℝ)/(16*6^m) = R/4 := by unfold R; rw [div_div]; congr 1; ring
  rw [t] at l u
  have b : ‖x‖ ≤ R := by linarith only [l,p]
  have w := flat_small h m
  have z : 4*R*‖secant a (quad a 0) (quad a x) m‖ ≤ 1 :=
    w 0 (by rw [norm_zero]; exact p.le) x b
  have s : 4*‖secant a 0 x (m+1)‖ ≤ 1 := by
    rw [secant_shift,zero_add,norm_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by norm_num))
      (norm_nonneg _)).trans z
  apply capture_return p w
  rw [← zero_start,← dist_zero_right]
  apply (dist_triangle _ ((quad a)^[m+1] x) _).trans
  rw [distance_eq,dist_zero_left,dist_zero_right]
  linarith only [u,l,p,mul_le_mul_of_nonneg_right s (norm_nonneg x)]

public theorem duration (h : a ∈ M) (b : NoShort a n)
    (u : i < j) (t : j ≤ n) (p : ‖critical i a‖ ≤ 1/(16*6^m))
    (v : ‖critical j a‖ ≤ 1/(16*6^m)) : i + m + 1 < j := by
  by_contra! e
  obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from u)
  have d : (1:ℝ)/(16*6^m) ≤ 1/(16*6^k) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
  apply b (k+1) (by omega)
  apply capture_pair h (critical i a) (p.trans d)
  rw [stage,show i+(k+1)=j by omega]
  exact v.trans d

public theorem elapsed (h : a ∈ M) (b : NoShort a n)
    (p : ∀ i ∈ J, i < n ∧ ‖critical i a‖ ≤ 1/(16*6^m)) :
    J.card * (m+1) ≤ n := by
  induction J using Finset.strongInductionOn generalizing n with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with rfl|k
    · simp
    obtain ⟨j,d,r⟩ := J.exists_max_image id k
    have y := (p j d).1
    have e : m+1 ≤ j := by
      by_contra! u
      have s : (1:ℝ)/(16*6^m) ≤ 1/(16*6^j) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
      apply b (j+1) (by omega)
      apply capture_pair h (0:ℂ) (by simp)
      rw [zero_start]
      exact (p j d).2.trans s
    have l := ih (J.erase j) (Finset.erase_ssubset d)
      (b.weaken (show j-(m+1) ≤ n by omega)) (fun z a ↦ by
        obtain ⟨v,t⟩ := Finset.mem_erase.mp a
        have k : z ≤ j := r z t
        have := duration h b (lt_of_le_of_ne k v) y.le (p z t).2 (p j d).2
        exact ⟨by omega,(p z t).2⟩)
    rw [← Finset.card_erase_add_one d,add_mul,one_mul]
    omega

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
