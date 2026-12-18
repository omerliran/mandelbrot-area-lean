module

public import MandelbrotArea.RimReturnGapTrap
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
# Paying the two cuts independently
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

@[expose] public def charge (B : ℝ) : ℝ := Real.exp (512*B)

public lemma charge_pos (B : ℝ) : 0 < charge B := Real.exp_pos _

public theorem pay (L : Book c y a₀ d b i B) (k : b ≤ i) (h : Route c y d i g)
    (t : Clear c y b i g) (o : ∀ v, g v = a₀ → 1/128 ≤ ‖v‖) :
    ∃ B' G, Book c y a₀ d b (i+1) B' ∧ Route c y d i G ∧ Clear c y b i G ∧
      G 0 = g 0 ∧ a₀ ∉ G '' disk ∧ ‖deriv g 0‖ * charge B ≤ ‖deriv G 0‖ * charge B' := by
  by_cases s : a₀ ∈ g '' disk
  · obtain ⟨v,m,u⟩ := s
    have p := o v u
    have z := norm_pos_iff.mp (show 0 < ‖v‖ by linarith only [p])
    obtain ⟨φ,H,e,w,N,Y⟩ := remove p (mem_ball_zero_iff.mp m)
    refine ⟨_,_,L.add k h t m z u,h.carve H e w,t.carve w,by rw [comp_apply,e],?_,?_⟩
    · rintro ⟨x,j,q⟩
      exact N ⟨x,j,h.sheet.inj (w j) m (q.trans u.symm)⟩
    rw [deriv_comp _ (h.sheet.ana _ (w origin)).differentiableAt
      (H.ana _ origin).differentiableAt,e,norm_mul]
    have E : charge (B + Univalent.Punctured.loss v) =
        charge B * Real.exp (512*Univalent.Punctured.loss v) := by
      unfold charge
      rw [mul_add,Real.exp_add]
    rw [E]
    have t' := mul_le_mul_of_nonneg_left Y
      (mul_nonneg (norm_nonneg (deriv g 0)) (charge_pos B).le)
    linarith only [t']
  exact ⟨_,g,L.skip,h,t,rfl,s,le_rfl⟩

public theorem endpoint (s : NoShort c (i+1)) (p : 0 < d) (L : Book c y y d 1 i B)
    (h : Route c y d i g) (t : Clear c y 1 i g) :
    ∃ B' G, Book c y y d 1 (i+1) B' ∧ Route c y d i G ∧ Clear c y 0 i G ∧
      G 0 = g 0 ∧ ‖deriv g 0‖ * charge B ≤ ‖deriv G 0‖ * charge B' := by
  by_cases z : 0 < i
  · obtain ⟨B',G,m,a,l,e,v,r⟩ := pay L z h t (fun _ q ↦ h.base s p z q)
    refine ⟨B',G,m,a,?_,e,r⟩
    intro j _ b x u
    by_cases q : j = 0
    · subst j
      exact fun K ↦ v ⟨x,u,K⟩
    exact l j (by omega) b x u
  exact ⟨_,g,L.skip,h,fun _ _ l ↦ by omega,rfl,le_rfl⟩

public theorem cuts (s : NoShort c (i+1)) (p : 0 < d) (r : 0 < R)
    (a : ‖y‖ + d ≤ 2*R) (l : R^2 ≤ dist (g 0) c)
    (Y : Book c y y d 1 i B) (C₀ : Book c y c d 0 i K)
    (h : Route c y d i g) (t : Clear c y 1 i g) :
    ∃ B' K' G, Book c y y d 1 (i+1) B' ∧ Book c y c d 0 (i+1) K' ∧
      Route c y d i G ∧ Clear c y 0 i G ∧ G 0 = g 0 ∧ c ∉ G '' disk ∧
      ‖deriv g 0‖ * (charge B*charge K) ≤ ‖deriv G 0‖ * (charge B'*charge K') := by
  obtain ⟨B',F,Y',u,f,m,j⟩ := endpoint s p Y h t
  obtain ⟨K',G,C',w,v,e,N,q⟩ := pay C₀ (Nat.zero_le i) u f
    (fun _ o ↦ u.value s r a (by rw [m];exact l) o)
  refine ⟨B',K',G,Y',C',w,v,e.trans m,N,?_⟩
  linarith only [mul_le_mul_of_nonneg_right j (charge_pos K).le,
    mul_le_mul_of_nonneg_right q (charge_pos B').le]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
