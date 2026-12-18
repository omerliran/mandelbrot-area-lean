module

public import MandelbrotArea.RimReturnPacking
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
# Lifting through every separated preimage while omitting the critical value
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

@[expose] public def CutRim (c : ℂ) (R κ β : ℝ) :=
  ∀ {i f g v}, Chart c R i f g → Away c R i (g 0) →
    κ * R^2 ≤ dist (g 0) c → g v = c → 1-‖v‖ ≤ β^2

@[expose] public def Carved (c : ℂ) (R β : ℝ) (i : ℕ) (x : ℂ) :=
  ∃ B f g, Budget c R β (i+1) B ∧ 1024*R ≤ ‖deriv f 0‖ + 2048*R*B ∧
    Chart c R i f g ∧ g 0 = x ∧ c ∉ g '' disk

public lemma carve_rim (k : CutRim c R κ β) (p : 0 ≤ β) (l : β ≤ 1/4)
    (h : Budget c R β i B) (w : 1024*R ≤ ‖deriv f 0‖ + 2048*R*B)
    (a : Chart c R i f g) (e : g 0 = x)
    (y : Away c R i x) (d : κ * R^2 ≤ dist x c) : Carved c R β i x := by
  subst x
  by_cases z : c ∈ g '' disk
  · obtain ⟨v,m,u⟩ := z
    have b := k a y d u
    obtain ⟨φ,F⟩ := trim (by linarith only [b,pow_le_pow_left₀ p l 2] : 1/2 ≤ ‖v‖)
      (mem_ball_zero_iff.mp m)
    refine ⟨_,_,_,h.add a y m u b,?_,a.carve F,by rw [comp_apply,F.zero],a.avoids F m u⟩
    unfold Univalent.Punctured.loss
    linarith only [w,F.deriv_loss a.target a.bound a.base]
  exact ⟨_,_,_,h.skip,w,a,rfl,z⟩

public theorem pull_rim (k : CutRim c R κ β) (p : 0 ≤ β) (l : β ≤ 1/4)
    (u : κ ≤ 1) (o : 0 < R)
    (h : (quad c)^[i] x = 0) (y : Away c R i x) (d : κ * R^2 ≤ dist x c) :
    Carved c R β i x := by
  induction i generalizing x with
  | zero =>
    rw [iterate_zero_apply] at h
    subst x
    obtain ⟨f,a,_,b⟩ := start c o (empty_subset _)
    exact carve_rim k p l (Budget.zero c R β) (by rw [b,mul_zero,add_zero]) a a.base y d
  | succ i ih =>
    rw [iterate_succ_apply] at h
    have t : Away c R i (quad c x) := fun j v ↦ by
      rw [← iterate_succ_apply]
      exact y _ (by omega)
    have Z : κ * R^2 ≤ dist (quad c x) c := by
      rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      have D : 1024*R ≤ ‖x‖ := y 0 (Nat.succ_pos _)
      exact (mul_le_of_le_one_left (sq_nonneg _) u).trans
        (pow_le_pow_left₀ o.le (by linarith only [D,o]) 2)
    obtain ⟨B,f,g,a,b,U,H,Q⟩ := ih h t Z
    obtain ⟨φ,F,M⟩ := U.lift Q (isPreconnected_singleton (x:=x))
      (fun z e ↦ by rw [mem_singleton_iff.mp e];exact ⟨0,Charts.center_mem,H⟩)
    obtain ⟨v,m,e⟩ := M rfl
    have i₀ : v = 0 := F.target.inj m Charts.center_mem (by
      rw [← F.solves v m,e,F.base,iterate_succ_apply,h])
    rw [i₀] at e
    exact carve_rim k p l a b F e y d

public theorem Missing.cut_rim (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < κ) (q : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R}, 0 < R → R < δ → CutRim c R κ β := by
  obtain ⟨δ,t,k⟩ := a.rim s p (show 1-β^2 < 1 by linarith only [sq_pos_of_pos q])
  refine ⟨δ,t,?_⟩
  intro R r h i f g v F A D E
  linarith only [k r h F A D E]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
