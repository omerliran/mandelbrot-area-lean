module

public import MandelbrotArea.RimReturnGapShorter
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
# Choosing a return before every large derivative loss in a prescribed central disk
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

public lemma subscale (p : 0 < T) :
    ∃ κ : ℝ, 0 < κ ∧ 32768*κ ≤ 1 ∧ 1024*κ*(3*T^2) ≤ 1 := by
  let B := 32768+3072*T^2
  have u : 0 < B := by unfold B; positivity
  refine ⟨1/B,by positivity,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_one u]
    unfold B
    linarith only [sq_nonneg T]
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_one u]
  unfold B
  linarith

public theorem Guided.shorten (h : Guided c n k L η) (s : NoShort c n)
    (q : j ≤ k) (a : ‖critical j c‖ ≤ T*L)
    (b : 16*‖dyn c (j+1)‖ ≤ 1)
    (t : 0 < κ) (u : 32768*κ ≤ 1) (r : 1024*κ*(3*T^2) ≤ 1) :
    ∃ i ≤ j+1, ∃ m < j, ∃ K ≤ L, Guided c i m K κ := by
  have N := h.short
  obtain ⟨i,o,I,_,w,m,H⟩ := descent (s.weaken (show j+1 ≤ n by omega)) b
  have e := pow_le_pow_left₀ (norm_nonneg _) a 2
  rw [mul_pow] at e
  rw [square_distance] at w
  have B : dist (critical i c) c ≤ 3*T^2*L^2 := by
    linarith only [w,e,mul_le_mul_of_nonneg_right b (sq_nonneg ‖critical j c‖),
      mul_nonneg (norm_nonneg (dyn c i)) (dist_nonneg (x:=critical i c) (y:=c))]
  obtain ⟨K,P,F⟩ := H.guided (s.weaken (by omega)) I B h.pos
    (fun j b ↦ h.earlier j (by omega)) t u r
  have J := H.pos
  have M := H.short
  exact ⟨i,o,_,by omega,K,P,F⟩

/-- At the new return, every earlier visit to the *original*
disk has derivative larger than 1/16 after the critical step. -/
public theorem Guided.early (h : Guided c n k L η) (s : NoShort c n)
    (t : 0 < κ) (u : 32768*κ ≤ 1) (r : 1024*κ*(3*T^2) ≤ 1) :
    ∃ i ≤ n, ∃ m ≤ k, ∃ K ≤ L, ∃ τ, (τ = η ∨ τ = κ) ∧ Guided c i m K τ ∧
      ∀ j < m, ‖critical j c‖ ≤ T*L → 1 < 16*‖dyn c (j+1)‖ := by
  classical
  by_cases a : ∃ j, j < k ∧ ‖critical j c‖ ≤ T*L ∧ 16*‖dyn c (j+1)‖ ≤ 1
  · obtain ⟨d,b,l⟩ := Nat.find_spec a
    obtain ⟨i,o,m,W,K,P,H⟩ := h.shorten s d.le b l t u r
    have N := h.short
    refine ⟨i,by omega,m,by omega,K,P,κ,.inr rfl,H,?_⟩
    intro j v x
    exact lt_of_not_ge fun y ↦ Nat.find_min a (v.trans W) ⟨by omega,x,y⟩
  exact ⟨n,le_rfl,k,le_rfl,L,le_rfl,η,.inl rfl,h,
    fun j v x ↦ lt_of_not_ge fun y ↦ a ⟨j,v,x,y⟩⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
