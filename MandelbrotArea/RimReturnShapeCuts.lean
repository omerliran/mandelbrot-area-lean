module

public import MandelbrotArea.RimReturnShapeBudget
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
# Preserving the normalized coordinate through every square root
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

namespace Shape

@[expose] public def Rim (c : ℂ) (R β : ℝ) :=
  ∀ {i f g v}, Chart c R i f g → (∀ j < i, R ≤ ‖(quad c)^[j] (g 0)‖) →
    R^2 ≤ dist (g 0) c → g v = c → 1-‖v‖ ≤ β^2

/-- Measure loss in the coordinate of the target F. -/
@[expose] public def Carved (c : ℂ) (R : ℝ) (F : ℂ → ℂ) (β : ℝ) (i : ℕ) (x : ℂ) :=
  ∃ B φ g, Record c R F β (i+1) B ∧ 1 ≤ ‖deriv φ 0‖ + 2*B ∧
    Sheet φ ∧ φ 0 = 0 ∧ MapsTo φ disk disk ∧
    Chart c R i (F ∘ φ) g ∧ g 0 = x ∧ c ∉ g '' disk

public lemma carve (k : Rim c R β) (p : 0 ≤ β) (l : β ≤ 1/4)
    (h : Record c R F β i B) (w : 1 ≤ ‖deriv φ 0‖ + 2*B)
    (b : Sheet φ) (z : φ 0 = 0) (t : MapsTo φ disk disk)
    (a : Chart c R i (F ∘ φ) g) (e : g 0 = x)
    (y : Outside c R F i x) (d : R^2 ≤ dist x c) :
    Carved c R F β i x := by
  subst x
  by_cases m₀ : c ∈ g '' disk
  · obtain ⟨v,m,u⟩ := m₀
    have j := k a (fun n e ↦ (y n e).1) d u
    obtain ⟨ψ,H⟩ := trim (by linarith only [j,pow_le_pow_left₀ p l 2] : 1/2 ≤ ‖v‖)
      (mem_ball_zero_iff.mp m)
    have s : Stored c R F i g := ⟨_,a,fun x q ↦ ⟨φ x,t q,rfl⟩⟩
    refine ⟨_,_,_,h.add s y m u j,?_,H.remaining b,by rw [comp_apply,H.zero,z],
      t.comp H.into,a.carve H,by rw [comp_apply,H.zero],a.avoids H m u⟩
    have G : MapsTo φ disk (ball 0 (1024*((1:ℝ)/1024))) := by norm_num;exact t
    unfold Univalent.Punctured.loss
    linarith only [w,H.deriv_loss b G z]
  exact ⟨_,_,_,h.skip,w,b,z,t,a,rfl,m₀⟩

public theorem pull (k : Rim c R β) (p : 0 ≤ β) (l : β ≤ 1/4)
    (o : 0 < R) (a : Chart c R 0 F F)
    (h : (quad c)^[i] x = 0) (y : Outside c R F i x)
    (d : R^2 ≤ dist x c) : Carved c R F β i x := by
  induction i generalizing x with
  | zero =>
    rw [iterate_zero_apply] at h
    subst x
    have U : Sheet (id : ℂ → ℂ) := ⟨fun _ _ ↦ analyticAt_id,injOn_id _⟩
    exact carve k p l (Record.zero c R F β) (by simp) U rfl (mapsTo_id _) a a.base y d
  | succ i ih =>
    rw [iterate_succ_apply] at h
    have t : Outside c R F i (quad c x) := fun j v ↦ by
      rw [← iterate_succ_apply]
      exact y _ (by omega)
    have Z : R^2 ≤ dist (quad c x) c := by
      rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ o.le (y 0 (Nat.succ_pos _)).1 2
    obtain ⟨B,φ,g,A,b,z,r,q,U,H,Q⟩ := ih h t Z
    obtain ⟨ψ,W,M⟩ := U.lift Q (isPreconnected_singleton (x:=x))
      (fun z e ↦ by rw [mem_singleton_iff.mp e];exact ⟨0,Charts.center_mem,H⟩)
    obtain ⟨v,m,e⟩ := M rfl
    have i₀ : v = 0 := W.target.inj m Charts.center_mem (by
      rw [← W.solves v m,e,W.base,iterate_succ_apply,h])
    rw [i₀] at e
    exact carve k p l A b z r q W e y d

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
