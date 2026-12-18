module

public import MandelbrotArea.RimReturnGapRotorTranslation
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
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
# Linear approximation on the inverse disk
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

namespace Rotor
variable {θ ν μ : ℝ}

public theorem taylor (p : 0 < R) (a : Differentiable ℂ f)
    (m : MapsTo f (ball y (R/8)) (closedBall (f y) R))
    (l : dist z y < R/8) :
    R*‖f z-f y-deriv f y*(z-y)‖ ≤ 128*dist z y ^ 2 := by
  have J (x : ℂ) (t : x ∈ ball y (R/8)) : ‖dslope f y x‖ ≤ 8 := by
    apply (Complex.norm_dslope_le_div_of_mapsTo_ball a.differentiableOn m t).trans
    field_simp
    norm_num
  have K : MapsTo (dslope f y) (ball y (R/8)) (closedBall (dslope f y y) 16) := by
    intro x t
    rw [mem_closedBall,dist_eq_norm]
    apply (norm_sub_le _ _).trans
    linarith only [J x t,J y (mem_ball_self (by positivity))]
  have X := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (fun x _ ↦ (a.analyticAt x).dslope.differentiableAt.differentiableWithinAt)
    K (mem_ball.mpr l)
  rw [dslope_same,dist_eq_norm] at X
  have E : f z-f y-deriv f y*(z-y) = (dslope f y z-deriv f y)*(z-y) := by
    rw [sub_mul,mul_comm (dslope f y z),← smul_eq_mul (z-y),sub_smul_dslope]
  rw [E,norm_mul,← dist_eq_norm z y]
  have V : R*‖dslope f y z-deriv f y‖ ≤ 128*dist z y := by
    field_simp at X
    linarith only [X]
  linarith only [mul_le_mul_of_nonneg_right V (dist_nonneg (x:=z) (y:=y))]

public theorem range (h : Backward.Inverse c y x q R)
    (r : ‖mulAt c x q‖ ≤ 2) (l : dist z x < R/8) :
    dist ((quad c)^[q] z) y < R ∧ ∀ i < q, (quad c)^[i] z ≠ 0 := by
  obtain ⟨g,Y,O⟩ := h
  have D := Y.slope origin
  rw [O] at D
  have P : z ∈ g '' ball 0 1 := by
    apply koebe_quarter Y.ana Y.inj
    rw [mem_ball,O]
    linarith only [l,D,mul_le_mul_of_nonneg_right r (norm_nonneg (deriv g 0))]
  obtain ⟨v,W,rfl⟩ := P
  refine ⟨mem_ball.mp (coord_at Y W).1,?_⟩
  intro i u b
  have H := Backward.through Y (Nat.sub_le q i)
  rw [show q-(q-i)=i by omega] at H
  exact Backward.omit_origin H (Nat.sub_pos_of_lt u) ⟨v,W,b⟩

public theorem approximation (h : Backward.Inverse c y x q R)
    (r : ‖mulAt c x q‖ ≤ 2) (l : dist z x < R/8) :
    R*‖(quad c)^[q] z-y-mulAt c x q*(z-x)‖ ≤ 128*dist z x ^ 2 := by
  have D : Differentiable ℂ (quad c)^[q] := fun w ↦ (state c w q).2.differentiableAt
  have P : 0 < R ∧ (quad c)^[q] x = y := by
    obtain ⟨g,Y,O⟩ := h
    exact ⟨Y.pos,by simpa [O] using Y.solves 0 origin⟩
  have M : MapsTo (quad c)^[q] (ball x (R/8)) (closedBall ((quad c)^[q] x) R) := by
    rw [P.2]
    exact fun w b ↦ mem_closedBall.mpr (range h r (mem_ball.mp b)).1.le
  have V := taylor P.1 D M l
  rw [P.2,(state c x q).2.deriv] at V
  exact V

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
