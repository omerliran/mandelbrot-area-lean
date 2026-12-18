module

public import MandelbrotArea.RimReturnShapeFactor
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
# A conformal coordinate for disks with a specified diameter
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

public lemma narrow (a : Chart c R 0 F F) (p : 0 < α) (q : α < 1) :
    Chart c R 0 (F ∘ linear α) (F ∘ linear α) ∧
    (F ∘ linear α) '' disk ⊆ F '' ball 0 α := by
  have h := (initial c p).1.source
  have k := (maps p).mono_right (ball_subset_ball q.le)
  have y : Sheet (F ∘ linear α) := ⟨fun _ m ↦ (a.target.ana _ (k m)).comp (h.ana _ m),
    a.target.inj.comp h.inj k⟩
  exact ⟨⟨y,by simp [linear,a.base],a.bound.comp k,y,fun _ _ ↦ rfl⟩,
    by rw [image_comp];exact image_mono (maps p).image_subset⟩

/-- Both chart coordinates are selected uniformly in the direction of w.
The larger image is in B(w,B R) and the smaller one reaches 2w. -/
public theorem diameter (b : 1 < B) (d : B ≤ 2) :
    ∃ (α : ℝ) (v : ℂ), 0 < α ∧ α < 1 ∧ ‖v‖ < 1 ∧
      ∀ {c : ℂ} {R : ℝ} {w : ℂ}, 0 < R → ‖w‖ = R →
      ∃ F f, Chart c (R/2) 0 F F ∧ Chart c (R/2) 0 f f ∧ f '' disk ⊆ F '' ball 0 α ∧
        f v = w+w ∧ MapsTo F disk (ball w (B*R)) := by
  let t := (B:ℂ)⁻¹
  have b₀ := zero_lt_one.trans b
  have t₀ : ‖t‖ < 1 := by
    rw [show t = (B:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg b₀.le]
    exact inv_lt_one_of_one_lt₀ b
  have y : ‖-t‖ < 1 := by rwa [norm_neg]
  let u := mobius t (-t)
  have U : ‖u‖ < 1 := norm_mobius_lt_one t₀ y
  obtain ⟨α,h,q⟩ := exists_between U
  have p := (norm_nonneg _).trans_lt h
  let v := u / (α:ℂ)
  have v₀ : ‖v‖ < 1 := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p]
    exact h
  refine ⟨α,v,p,q,v₀,?_⟩
  intro c R w o j
  have w₀ : w ≠ 0 := norm_pos_iff.mp (j.symm ▸ o)
  have B₀ := Complex.ofReal_ne_zero.mpr b₀.ne'
  let F := fun z ↦ w - w*(B:ℂ)*mobius t z
  have s : Sheet F := by
    refine ⟨fun _ m ↦ analyticAt_const.sub (analyticAt_const.mul (mob_ana t₀ _ m)),?_⟩
    intro x a z l e
    exact injOn_mobius t₀ a l (mul_left_cancel₀ (mul_ne_zero w₀ B₀)
      (sub_right_injective (b:=w) e))
  have k : MapsTo F disk (ball w (B*R)) := by
    intro z m
    change w - w*(B:ℂ)*mobius t z ∈ ball w (B*R)
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_mul,
      j,Complex.norm_real,Real.norm_of_nonneg b₀.le,mul_comm R B]
    exact mul_lt_of_lt_one_right (by positivity) (norm_mobius_lt_one t₀ (mem_ball_zero_iff.mp m))
  have A : Chart c (R/2) 0 F F := by
    refine ⟨s,?_,k.mono_right (ball_subset_ball' ?_),s,fun _ _ ↦ rfl⟩
    · unfold F t
      rw [mobius_zero,mul_inv_cancel_right₀ B₀,sub_self]
    rw [dist_zero_right,j]
    linarith only [mul_le_mul_of_nonneg_right d o.le,o]
  refine ⟨_,_,A,(narrow A p q).1,(narrow A p q).2,?_,k⟩
  have j₀ : mobius t u = -t := mobius_mobius t₀ y
  rw [comp_apply,linear,show (α:ℂ)*v = u from mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  unfold F
  rw [j₀,mul_neg,show t = (B:ℂ)⁻¹ from rfl,mul_inv_cancel_right₀ B₀,sub_neg_eq_add]

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
