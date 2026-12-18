module

public import MandelbrotArea.RimReturnGapPenalty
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
# An inverse pull with variable costs for avoiding the critical value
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

public theorem weighted_pull (s : NoShort c n) (p : 0 < d)
    (e : (quad c)^[n] x = y)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y)
    (ν : ℕ → ℝ) (v : ∀ j < n, 0 < ν j ∧ ν j ≤ 1)
    (w : ∀ i < n, ∀ g, Route c y d i g → Clear c y 0 i g →
      g 0 = (quad c)^[n-i] x → ∀ z, g z = c → ν i ≤ 128*‖z‖) :
    ∃ g B K, Route c y d n g ∧ Clear c y 1 n g ∧ g 0 = x ∧
      Book c y y d 1 n B ∧ Book c y c d 0 n K ∧
      d * (∏ i ∈ Finset.range n, ν i) ≤ ‖mulAt c x n‖ * ‖deriv g 0‖ * (charge B*charge K) := by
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
    obtain ⟨g,B,K,h,t,z,Y,C₀,l⟩ := ih (s.weaken (Nat.le_succ _)) e
      (fun j a ↦ by rw [← iterate_succ_apply]; exact u (j+1) (by omega))
      (fun j a ↦ v j (by omega))
      (fun j a F H U m ↦ w j (by omega) F H U (by
        rw [show i+1-j=i-j+1 by omega,iterate_succ_apply,m]))
    obtain ⟨r,b⟩ := v i (Nat.lt_succ_self _)
    obtain ⟨B',K',G,T,V,A,L,H,N,Q⟩ := scaled_cuts s p r b
      (fun F J R a ↦ w i (Nat.lt_succ_self _) F J R (by
        rw [a,z,show i+1-i=1 by omega,iterate_one])) Y C₀ h t
    have g' := H.trans z
    obtain ⟨φ,o,F,M,D⟩ := A.next L N g' (u 0 (Nat.succ_pos _))
    refine ⟨φ,B',K',o,F,M,T,V,?_⟩
    rw [D,g',Finset.prod_range_succ,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right l r.le).trans
    linarith only [mul_le_mul_of_nonneg_left Q (norm_nonneg (mulAt c (quad c x) i))]

public lemma Route.misses_mark (h : Route c y d i g) (t : Clear c y 0 i g)
    (e : (quad c)^[n] x = y)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y)
    (b : j ≤ n) (l : j+i ≠ n) :
    (quad c)^[j] x ∉ g '' disk := by
  rintro ⟨z,m,E⟩
  rcases l.lt_or_gt with a|a
  · have Q := mem_ball.mp (h.target _ m)
    rw [E,← iterate_add_apply] at Q
    exact Q.not_ge (u _ (by omega))
  apply t (n-j) (Nat.zero_le _) (by omega) _ m
  rw [E,← iterate_add_apply,Nat.sub_add_cancel b,e]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
