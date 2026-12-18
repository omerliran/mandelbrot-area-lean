module

public import MandelbrotArea.RimReturnGapSelf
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
# Charging a single deep passage through the critical value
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

/-- An omitted comparison point controls the cost of removing a critical value
even for charts passing very close to that value. -/
public lemma relative (a : Sheet g) (m : z ∉ g '' disk)
    (p : 0 < κ) (l : κ ≤ 1) (r : κ * dist z c ≤ dist (g 0) c) (e : g v = c) :
    κ ≤ 128*‖v‖ := by
  by_cases t : 1/2 ≤ ‖v‖
  · linarith only [l,t]
  have b : ‖v‖ < 1 := by linarith only [not_le.mp t]
  have D := dist_pos.mpr (Sheet.no_point m (z:=0) (by simp))
  have J : stretch ‖v‖ - 1 ≤ 16 * ‖v‖ := by
    have w : 0 < 1-‖v‖ := sub_pos.mpr b
    have T : (1/2:ℝ)^2 ≤ (1-‖v‖)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [not_le.mp t]) 2
    rw [sub_le_iff_le_add,stretch,div_pow,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left T (norm_nonneg v)]
  have E := (a.increment m b).trans (mul_le_mul_of_nonneg_right J D.le)
  rw [e,dist_comm] at E
  apply le_of_mul_le_mul_right _ D
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle_right (g 0) z c) p.le,
    mul_le_mul_of_nonneg_right l (dist_nonneg (x:=g 0) (y:=c)),r,E,
    mul_nonneg (norm_nonneg v) D.le]

public theorem remove_scaled (p : 0 < κ) (w : κ ≤ 1) (b : κ ≤ 128*‖v‖) (l : ‖v‖ < 1) :
    ∃ φ, Sheet φ ∧ φ 0 = 0 ∧ MapsTo φ disk disk ∧ v ∉ φ '' disk ∧
      κ ≤ ‖deriv φ 0‖ * Real.exp (512*Univalent.Punctured.loss v) := by
  by_cases d : 1/128 ≤ ‖v‖
  · obtain ⟨φ,a,o,t,m,q⟩ := remove d l
    exact ⟨φ,a,o,t,m,w.trans q⟩
  have k : ¬1/2 ≤ ‖v‖ := by linarith only [not_le.mp d]
  have t := Real.add_one_le_exp (512*Univalent.Punctured.loss v)
  let φ := fun z ↦ v*z
  have a : 0 < ‖v‖ := by linarith only [b,p]
  have z := norm_pos_iff.mp a
  refine ⟨φ,⟨fun _ _ ↦ analyticAt_const.mul analyticAt_id,
    fun _ _ _ _ h ↦ mul_left_cancel₀ z h⟩,mul_zero _,?_,?_,?_⟩
  · intro x h
    rw [Renorm.disk,mem_ball_zero_iff]
    exact (norm_mul v x).trans_lt ((mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp h)).trans l)
  · rintro ⟨x,h,p⟩
    have X := mul_left_cancel₀ z (show v*x = v*1 from p.trans (mul_one _).symm)
    rw [X] at h
    simpa using mem_ball_zero_iff.mp h
  have E : deriv φ 0 = v := by
    rw [show deriv φ 0 = _ from ((hasDerivAt_id' (0:ℂ)).const_mul v).deriv,mul_one]
  have P : 1/4 ≤ Univalent.Punctured.loss v := by
    unfold Univalent.Punctured.loss
    exact (show (1:ℝ)/4 = (1/2)^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) (by linarith only [not_le.mp k]) _)
  rw [E]
  linarith only [b,mul_le_mul_of_nonneg_left (show (128:ℝ) ≤
    Real.exp (512*Univalent.Punctured.loss v) by linarith only [P,t]) a.le]

public theorem pay_scaled (p : 0 < κ) (w : κ ≤ 1) (L : Book c y a₀ d b i B) (k : b ≤ i) (h : Route c y d i g)
    (t : Clear c y b i g) (o : ∀ v, g v = a₀ → κ ≤ 128*‖v‖) :
    ∃ B' G, Book c y a₀ d b (i+1) B' ∧ Route c y d i G ∧ Clear c y b i G ∧
      G 0 = g 0 ∧ a₀ ∉ G '' disk ∧ κ * (‖deriv g 0‖ * charge B) ≤ ‖deriv G 0‖ * charge B' := by
  by_cases s : a₀ ∈ g '' disk
  · obtain ⟨v,m,u⟩ := s
    have r := o v u
    have z := norm_pos_iff.mp (show 0 < ‖v‖ by linarith only [p,r])
    obtain ⟨φ,H,e,w,N,Y⟩ := remove_scaled p w r (mem_ball_zero_iff.mp m)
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
  exact ⟨_,g,L.skip,h,t,rfl,s,
    mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (charge_pos _).le) w⟩


public theorem scaled_cuts (s : NoShort c (i+1)) (p : 0 < d) (r : 0 < κ) (l : κ ≤ 1)
    (u : ∀ F, Route c y d i F → Clear c y 0 i F → F 0 = g 0 →
      ∀ v, F v = c → κ ≤ 128*‖v‖)
    (Y : Book c y y d 1 i B) (C₀ : Book c y c d 0 i K)
    (h : Route c y d i g) (t : Clear c y 1 i g) :
    ∃ B' K' G, Book c y y d 1 (i+1) B' ∧ Book c y c d 0 (i+1) K' ∧
      Route c y d i G ∧ Clear c y 0 i G ∧ G 0 = g 0 ∧ c ∉ G '' disk ∧
      κ * (‖deriv g 0‖ * (charge B*charge K)) ≤ ‖deriv G 0‖ * (charge B'*charge K') := by
  obtain ⟨B',F,Y',a,f,m,j⟩ := endpoint s p Y h t
  obtain ⟨K',G,C',w,v,e,N,q⟩ := pay_scaled r l C₀ (Nat.zero_le i) a f (u F a f m)
  refine ⟨B',K',G,Y',C',w,v,e.trans m,N,?_⟩
  linarith only [mul_le_mul_of_nonneg_right j (mul_nonneg r.le (charge_pos K).le),
    mul_le_mul_of_nonneg_right q (charge_pos B').le]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
