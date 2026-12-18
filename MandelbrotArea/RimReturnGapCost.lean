module

public import MandelbrotArea.RimReturnGapLift
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The radius loss is bounded independently of the first-entry duration
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

public theorem pull (s : NoShort c n) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j] x‖ ∧ d ≤ dist ((quad c)^[j] x) y) :
    ∃ g B K, Route c y d n g ∧ Clear c y 1 n g ∧ g 0 = x ∧
      Book c y y d 1 n B ∧ Book c y c d 0 n K ∧
      d ≤ ‖mulAt c x n‖ * ‖deriv g 0‖ * (charge B*charge K) := by
  induction n generalizing x with
  | zero =>
    rw [iterate_zero_apply] at e
    subst x
    obtain ⟨g,h,w,z,l⟩ := start c y p
    refine ⟨g,0,0,h,w,z,Book.empty _ _ _ _ _,Book.empty _ _ _ _ _,?_⟩
    rw [show mulAt c y 0 = 1 from rfl,l]
    simp [charge]
  | succ i ih =>
    rw [iterate_succ_apply] at e
    have t (j) (v : j < i) :
        R ≤ ‖(quad c)^[j] (quad c x)‖ ∧ d ≤ dist ((quad c)^[j] (quad c x)) y := by
      rw [← iterate_succ_apply]
      exact u (j+1) (by omega)
    obtain ⟨g,B,K,h,w,z,Y,C₀,l⟩ := ih (s.weaken (Nat.le_succ _)) e t
    have X : R ≤ ‖x‖ ∧ d ≤ dist x y := u 0 (Nat.succ_pos i)
    have k : R^2 ≤ dist (g 0) c := by
      rw [z,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ r.le X.1 2
    obtain ⟨B',K',G,T,V,A,L,H,N,Q⟩ := cuts s p r a k Y C₀ h w
    have g' := H.trans z
    obtain ⟨φ,o,F,M,D⟩ := A.next L N g' X.2
    refine ⟨φ,B',K',o,F,M,T,V,?_⟩
    rw [D,g']
    apply l.trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left Q (norm_nonneg _)

/-- A universal constant, with no dependence on the length of the orbit. -/
@[expose] public def price : ℝ := charge (10^23)*charge (10^23)

public lemma price_pos : 0 < price := mul_pos (charge_pos _) (charge_pos _)

public lemma charge_bound {α : ℝ} (h : Book c y a₀ d b i α) : charge α ≤ charge (10^23) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.bound (by norm_num))

public theorem inverse_size (s : NoShort c n) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j] x‖ ∧ d ≤ dist ((quad c)^[j] x) y) :
    ∃ g, Route c y d n g ∧ Clear c y 1 n g ∧ g 0 = x ∧
      d ≤ ‖mulAt c x n‖ * ‖deriv g 0‖ * price := by
  obtain ⟨g,B,K,h,w,z,Y,C₀,l⟩ := pull s p r a e u
  have Q : charge B*charge K ≤ price :=
    mul_le_mul (charge_bound Y) (charge_bound C₀) (charge_pos _).le (charge_pos _).le
  exact ⟨g,h,w,z,l.trans (mul_le_mul_of_nonneg_left Q (by positivity))⟩

public theorem derivative (s : NoShort c (n+1)) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (e : (quad c)^[n] x = y)
    (u : ∀ j < n, R ≤ ‖(quad c)^[j] x‖ ∧ d ≤ dist ((quad c)^[j] x) y) :
    d ≤ ‖mulAt c x n‖ * (4*(dist x c+8*R^2)) * price := by
  obtain ⟨g,h,_,z,l⟩ := inverse_size (s.weaken (Nat.le_succ n)) p r a e u
  have t := h.width s r a
  rw [z] at t
  exact l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t (norm_nonneg _)) price_pos.le)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
