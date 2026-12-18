module

public import MandelbrotArea.RamifiedTangent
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
# Factoring the dynamical derivative at a shorter-period collision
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

public lemma add (f g : ℂ → ℂ) (q b : ℕ) (z : ℂ) :
    slope f g (q+b) z = slope f (atStep f g b) q z * slope f g b z :=
  NeutralCycle.weight_add _ _ _ _

public lemma tail (h : Lift f g (q+b)) : Lift f (atStep f g b) q := by
  refine ⟨h.param,h.step_ana _,?_,?_⟩
  · intro u v
    rw [atStep,← iterate_add_apply]
    exact h.ends u v
  · intro u v
    have k := h.reg u v
    rw [add] at k
    exact left_ne_zero_of_mul k

public lemma factor (f g : ℂ → ℂ) (q b : ℕ) (x : ℂ) :
    slope f g (q+1+b) x =
      (slope f (atStep f g (1+b)) q x * (2*atStep f g b x)) * slope f g b x := by
  rw [Nat.add_assoc,add,add f g 1 b,mul_assoc]
  have y : slope f (atStep f g b) 1 x = 2*atStep f g b x := by
    rw [slope,mulAt_step _ _ 0]
    exact mul_one _
  rw [y]

public lemma next_zero (w : atStep f g b 0 = 0) : atStep f g (1+b) 0 = f 0 := by
  unfold atStep at w ⊢
  rw [iterate_add_apply,w,iterate_one,quad]
  ring

public lemma collision_zero (q : ℕ) (w : atStep f g b 0 = 0) :
    slope f g (q+1+b) 0 = 0 := by rw [factor,w]; ring

public theorem factor_derivative (h : Lift f g (q+1+b)) (w : atStep f g b 0 = 0) :
    deriv (slope f g (q+1+b)) 0 =
      (dyn (f 0) q * (2*deriv (atStep f g b) 0)) * slope f g b 0 := by
  have k : Lift f g (q+(1+b)) := by rwa [← Nat.add_assoc]
  have z := ((tail k).slope_ana q _ zero_disk).differentiableAt.hasDerivAt
  have a := ((h.step_ana b _ zero_disk).differentiableAt.hasDerivAt).const_mul 2
  have e := ((z.mul a).mul ((h.slope_ana b _ zero_disk).differentiableAt.hasDerivAt)).deriv
  have t : slope f g (q+1+b) =
      (slope f (atStep f g (1+b)) q * (fun u ↦ 2*atStep f g b u)) * slope f g b :=
    funext (factor f g q b)
  rw [t,e]
  simp only [Pi.mul_apply,w,mul_zero,zero_mul,zero_add,add_zero]
  rw [slope,next_zero w]
  rfl

public theorem identity (h : Lift (param a d) g (q+1+b)) (e : critical q a = 0)
    (w : atStep (param a d) g b 0 = 0) :
    deriv (slope (param a d) g (q+1+b)) 0 ^ 2 =
      -2*d*centerDerivative a q * (mulAt a (g 0) b)^2 := by
  have t := tangent (d := d) e w (h.step_ana b _ zero_disk)
    (fun z m ↦ (tail h).ends z (zone_in m))
  rw [factor_derivative h w,param_zero,slope,param_zero,centerDerivative]
  linear_combination 4*dyn a q*(mulAt a (g 0) b)^2 * t

end
end MandelbrotArea.Periods.Ramified
