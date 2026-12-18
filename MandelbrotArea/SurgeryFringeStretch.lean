module

public import MandelbrotArea.SurgeryAttachPressure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# A localized fourth-power estimate for the omitted value of a univalent chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public lemma stretch (p : 0 < δ) (a : 0 ≤ T) (b : T < D)
    (d : δ^2/2 ≤ D^2-T^2) (e : D ≤ 3*T) :
    Univalent.stretch (T/D) * δ^4 ≤ 1024*T^4 := by
  have y := a.trans_lt b
  have v := sub_pos.mpr b
  have h : (1+T/D)/(1-T/D) = (D+T)/(D-T) := by
    have q : 0 < 1-T/D := sub_pos.mpr ((div_lt_one y).mpr b)
    field_simp
  rw [Univalent.stretch,h,show δ^4 = (δ^2)^2 by ring,← mul_pow,
    show 1024*T^4 = (32*T^2)^2 by ring]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ v]
  apply le_of_mul_le_mul_right _ (show 0 < D+T by positivity)
  have r := pow_le_pow_left₀ (by positivity)
    (show D+T ≤ 4*T by linarith only [e]) 2
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg δ),
    mul_le_mul_of_nonneg_right d (sq_nonneg T)]

public lemma defect (v : ‖z‖ < 1) :
    1-‖z‖ ≤ 1-‖z‖^2 ∧ 1-‖z‖^2 ≤ 2*(1-‖z‖) := by
  constructor
  · linarith only [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr v.le)]
  linarith only [sq_nonneg (1-‖z‖)]

public lemma circle (v : ‖z‖ < 1) (t : ‖w‖ = 1 - (1-‖z‖)/2) :
    Univalent.stretch ‖mobius z w‖ * (1-‖z‖)^4 ≤ 1024*‖w-z‖^4 := by
  have p := sub_pos.mpr v
  have u : ‖w‖ < 1 := by linarith only [t,p]
  have a := Pick.interior v u
  have d := Pick.defect z w
  rw [mobius_def,norm_div,norm_sub_rev z w,norm_sub_rev (1:ℂ)]
  apply stretch p (norm_nonneg _) a
  · have h := mul_le_mul (defect v).1 (defect u).1
      (sub_nonneg.mpr u.le) (p.le.trans (defect v).1)
    linarith only [d,h,congrArg (fun x ↦ (1-‖z‖)*x) t]
  have h := mul_le_mul (defect v).2 (defect u).2
    ((sub_nonneg.mpr u.le).trans (defect u).1) (by positivity)
  have y := pow_le_pow_left₀ (by positivity)
    (show (1-‖z‖)/2 ≤ ‖w-z‖ by linarith only [t,norm_sub_norm_le w z]) 2
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [d,h,y,congrArg (fun x ↦ (1-‖z‖)*x) t]

public theorem circle_bound (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (t : ‖w‖ = 1 - (1-‖z‖)/2) (p : dist (Dirichlet.g G z) c ≤ D) :
    dist (Arc.extended G w) c * (1-‖z‖)^4 ≤ 1024*D*‖w-z‖^4 := by
  have u : ‖w‖ < 1 := by linarith only [t,v]
  have a : c ∉ (Dirichlet.g G ∘ mobius z) '' ball 0 1 := by
    rintro ⟨y,b,h⟩
    exact Approach.omission s G ⟨_,mapsTo_mobius v b,h⟩
  have j := ((Approach.univalent G).shifted v).outside a (norm_mobius_lt_one v u)
  rw [comp_apply,comp_apply,mobius_zero,mobius_mobius v u] at j
  rw [Arc.restrict G (mem_ball_zero_iff.mpr u)]
  apply (mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (1-‖z‖)^4)).trans
  rw [mul_right_comm,mul_right_comm (1024:ℝ)]
  exact mul_le_mul (circle v t) p dist_nonneg (by positivity)

end Fringe

end
end MandelbrotArea.Periods.Surgery
