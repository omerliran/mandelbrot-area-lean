module

public import MandelbrotArea.SurgeryMarginContact
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Following the segment from an arbitrary mark to the omitted parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def ray (a z : ℂ) (u : ℝ) := a+(u:ℂ)*z

public lemma distance (a : ℂ) (w : ‖z‖ = 1) (l : s ≤ t) :
    dist (ray a z t) (ray a z s) = t-s := by
  rw [dist_eq_norm,ray,ray,add_sub_add_left_eq_sub,← sub_mul,norm_mul,w,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr l)]

public lemma direction (s : c ∉ attracting) (m : x ∈ H.val) (d : ℝ) :
    ∃ a z : ℂ, ‖z‖ = 1 ∧ ray a z d = c ∧ ray a z (d - dist c x) = x := by
  have p : 0 < dist c x := dist_pos.mpr (fun e ↦ outside_component s H (e.symm ▸ m))
  let z := (c-x)/(dist c x:ℂ)
  have y : (dist c x:ℂ)*z = c-x := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')
  refine ⟨c-(d:ℂ)*z,z,?_,sub_add_cancel _ _,?_⟩
  · unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,div_self p.ne']
  rw [ray,Complex.ofReal_sub,sub_mul,show (dist c x:ℂ)*z = c-x from y]
  ring

public structure Track (H : ↑components) (a z : ℂ) (h₀ t : ℝ) : Prop where
  unit : ‖z‖ = 1
  pos : 0 < h₀
  order : h₀ ≤ t
  open_disk : ∀ v ∈ Icc h₀ t, v - v^2/(128*t) ≤ radius H (ray a z v)

public lemma cross (s : c ∉ attracting) (p : 0 < h₀) (l : h₀ ≤ d) (u : ‖z‖ = 1)
    (w : ray a z d = c) (b : h₀-h₀^2/(128*d) < radius H (ray a z h₀)) :
    ∃ t, Track H a z h₀ t ∧ t ≤ d ∧ radius H (ray a z t) = t-t^2/(128*d) := by
  let f := fun v ↦ radius H (ray a z v) - (v-v^2/(128*d))
  have q := p.trans_le l
  have r : Continuous (ray a z) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have g : Continuous f := ((continuous_infDist_pt _).comp r).sub
    (continuous_id'.sub ((continuous_id'.pow 2).div_const _))
  have j : f d ≤ 0 := by
    unfold f
    rw [w,radius,infDist_zero_of_mem (show c ∈ H.valᶜ from outside_component s H)]
    have y : d^2/(128*d) = d/128 := by field_simp
    linarith only [y,q]
  have z₀ : Continuous (fun v ↦ f (v+h₀)) := g.comp (continuous_id'.add continuous_const)
  obtain ⟨v,t,h,e,y⟩ := Cone.first_zero z₀ (by simpa [f] using b)
    (sub_nonneg.mpr l) (by simpa using j)
  have m : h₀ ≤ v+h₀ := by linarith only [t]
  have k : v+h₀ ≤ d := by linarith only [h]
  refine ⟨v+h₀,⟨u,p,m,?_⟩,k,sub_eq_zero.mp e⟩
  rintro r ⟨a₀,b₀⟩
  have C := y (r-h₀) ⟨sub_nonneg.mpr a₀,by linarith only [b₀]⟩
  rw [sub_add_cancel] at C
  refine le_trans (sub_le_sub_left ?_ _) (sub_nonneg.mp C)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left k (by norm_num))

end Margin

end
end MandelbrotArea.Periods.Surgery
