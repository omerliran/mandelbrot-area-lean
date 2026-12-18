module

public import MandelbrotArea.RimReturnGapTransfer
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
# Using the initial orbit point to protect each earlier lift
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

public theorem origin_cuts (s : NoShort c (i+1)) (p : 0 < d)
    (u : d ≤ dist ((quad c)^[i] a₀) y)
    (l : dist a₀ c ≤ dist (g 0) c) (v : g 0 ≠ c)
    (Y : Book c y y d 1 i B) (C₀ : Book c y c d 0 i K)
    (h : Route c y d i g) (t : Clear c y 1 i g) :
    ∃ B' K' G, Book c y y d 1 (i+1) B' ∧ Book c y c d 0 (i+1) K' ∧
      Route c y d i G ∧ Clear c y 0 i G ∧ G 0 = g 0 ∧ c ∉ G '' disk ∧
      ‖deriv g 0‖ * (charge B*charge K) ≤ ‖deriv G 0‖ * (charge B'*charge K') := by
  obtain ⟨B',F,Y',q,f,m,j⟩ := endpoint s p Y h t
  have N : a₀ ∉ F '' disk := by
    rintro ⟨x,b,rfl⟩
    exact (mem_ball.mp (q.target _ b)).not_ge u
  have r := dist_pos.mpr v
  have Q (z) (b : F z = c) : 1/128 ≤ ‖z‖ :=
    not_deep q.sheet r (by rw [m]) ⟨a₀,N,by linarith only [l,r]⟩ b
  obtain ⟨K',G,C',w,o,e,b,k⟩ := pay C₀ (Nat.zero_le i) q f Q
  refine ⟨B',K',G,Y',C',w,o,e.trans m,b,?_⟩
  linarith only [mul_le_mul_of_nonneg_right j (charge_pos K).le,
    mul_le_mul_of_nonneg_right k (charge_pos B').le]

public theorem protected_pull (s : NoShort c n) (p : 0 < d)
    (e : (quad c)^[n] x = y)
    (u : ∀ j < n, d ≤ dist ((quad c)^[j] x) y)
    (b : ∀ j < n, d ≤ dist ((quad c)^[j] a₀) y)
    (v : ∀ j < n, dist a₀ c ≤ dist ((quad c)^[j+1] x) c ∧ (quad c)^[j+1] x ≠ c) :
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
    obtain ⟨g,B,K,h,w,z,Y,C₀,l⟩ := ih (s.weaken (Nat.le_succ _)) e
      (fun j a ↦ by rw [← iterate_succ_apply]; exact u (j+1) (by omega))
      (fun j a ↦ b j (by omega))
      (fun j a ↦ by rw [← iterate_succ_apply]; exact v (j+1) (by omega))
    have J := v 0 (Nat.succ_pos _)
    rw [show (quad c)^[0+1] x = quad c x from rfl,← z] at J
    obtain ⟨B',K',G,T,V,A,L,H,N,Q⟩ := origin_cuts s p (b i (Nat.lt_succ_self _))
      J.1 J.2 Y C₀ h w
    have g' := H.trans z
    obtain ⟨φ,o,F,M,D⟩ := A.next L N g' (u 0 (Nat.succ_pos _))
    refine ⟨φ,B',K',o,F,M,T,V,?_⟩
    rw [D,g']
    apply l.trans
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left Q (norm_nonneg _)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
