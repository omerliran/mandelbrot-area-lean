module

public import MandelbrotArea.SurgeryFringeSpread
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
# Placement of nearby satellite centers from a single parent collar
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

public lemma radial (v : ‖z‖ < 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ dist a z = 1-‖z‖ := by
  let a := Complex.exp (↑z.arg*Complex.I)
  have y : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨a,y,?_⟩
  have t : a-z = ↑(1-‖z‖:ℝ) * a := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
    exact congrArg (a - ·) (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [dist_eq_norm,t,norm_mul,y,mul_one,Complex.norm_real,Real.norm_of_nonneg
    (sub_nonneg.mpr v.le)]

public lemma move (h : Collar G r) (v : ‖z‖ < 1) (q : 1-‖z‖ ≤ r)
    (t : Contact G V w k F) (g : 8 < (1-‖z‖)*k) (e : dist w z ≤ 2*(1-‖z‖)) :
    1 ≤ ‖F 0‖ ∧ ‖F 0‖ ≤ 1+r ∧ ‖F 0‖ ≤ 1+(1-‖z‖) ∧
      dist (F 0) z ≤ 3*(1-‖z‖) ∧ Arc.extended G (F 0) = (central V).val := by
  have p := sub_pos.mpr v
  have d := Attach.angle_size (by linarith only [norm_nonneg z]) g
  have j := (h.smaller p q).arc t.unit
  obtain ⟨m,y⟩ := t.center j (by linarith only [d,norm_nonneg z])
  have b := mem_ball.mp m
  have a := norm_le_norm_sub_add (F 0) w
  rw [← dist_eq_norm,t.unit] at a
  exact ⟨(t.outside _ (mem_ball_self one_pos)).le,by linarith only [a,b,q],
    by linarith only [a,b],by linarith only [dist_triangle (F 0) w z,e,b],y⟩

public theorem child (s : c ∉ attracting) (b : ‖c‖ ≤ 2) (h : Collar G r)
    (v : ‖z‖ < 1) (p : dist (Dirichlet.g G z) c ≤ D)
    (q : 1-‖z‖ ≤ r) (m : 8 ≤ 2048*D*(1+r)^i) (t : i*(1-‖z‖) ≤ 1/2)
    (l : 32 ≤ (1-‖z‖)*times n G) :
    ∃ V : ↑components, period V ≤ n ∧
      dist c (central V).val ≤ 331776*D ∧ (1-‖z‖)*times n G < 32*times n V ∧
      ∃ (k : ℕ) (w : ℂ) (F : ℂ → ℂ), Contact G V w k F := by
  obtain ⟨a,y,a₀⟩ := radial v
  obtain ⟨k,w,h₀,n₀,x,f,d⟩ := Attach.angle y (sub_pos.mpr v) (by linarith only [norm_nonneg z])
  obtain ⟨V,F,_,o⟩ := all_satellites G h₀ n₀
  obtain ⟨e,u⟩ := Attach.child_period o.periods (one_pos.trans n₀) (sub_pos.mpr v) f l
  obtain ⟨w₁,w₂,w₃,w₄,w₅⟩ := move h v q o x (by
    linarith only [d,a₀,dist_triangle w a z])
  have j := extension s b h v p m t w₁ w₂ w₃ w₄
  rw [w₅,dist_comm] at j
  exact ⟨V,e,j,u,k,w,F,o⟩

end Fringe

end
end MandelbrotArea.Periods.Surgery
