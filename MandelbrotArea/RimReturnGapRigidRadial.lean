module

public import MandelbrotArea.RimReturnGapRigidFirst
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# Transfer from the marked orbit to a prescribed radial location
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def AtRadius (c : ℂ) (j : ℕ) (L v ε : ℝ) :=
  ‖dyn c j‖ ≤ ε ∧ |dist (critical j c) c - v| ≤ ε*L^2

@[expose] public def cost (T : ℝ) := 6*T+5*T*(T+loss T)

public lemma cost_pos (t : 1 ≤ T) : 0 < cost T := by
  have := loss_pos t
  unfold cost; positivity

public lemma Marked.radial (h : Marked c y k L T) (t : 1 ≤ T) (p : 0 < L)
    (l : i ≤ k) (a : R ≤ 2*T*L) (u : ‖(quad c)^[i] y‖ ≤ R)
    (q : 0 < ε) (z : ε ≤ 1) (o : ‖dyn c i‖*L ≤ ε)
    (w : R-‖(quad c)^[i] y‖ ≤ loss T*ε*L) :
    AtRadius c (i+1) L (R^2) (cost T*ε) := by
  have H : dist ((quad c)^[i] y) (critical i c) ≤ T*ε*L := by
    linarith only [h.distance _ l,mul_le_mul_of_nonneg_left o
      (show 0 ≤ T*L by positivity)]
  have J : ‖critical i c‖ ≤ 3*T*L := by
    have F := dist_triangle_left (critical i c) 0 ((quad c)^[i] y)
    rw [dist_zero_right,dist_zero_right] at F
    linarith only [F,H,u,a,mul_le_mul_of_nonneg_left z (show 0 ≤ T*L by positivity)]
  have G := loss_pos t
  constructor
  · rw [critical_step]
    unfold cost
    linarith only [mul_le_mul_of_nonneg_left o (zero_le_one.trans t),
      mul_le_mul_of_nonneg_right J (norm_nonneg (dyn c i)),
      show 0 ≤ T*(T+loss T)*ε by positivity]
  have M : |‖critical i c‖-R| ≤ (T+loss T)*ε*L := by
    have E := abs_le.mp (abs_norm_sub_norm_le ((quad c)^[i] y) (critical i c))
    rw [dist_eq_norm] at H
    apply abs_le.mpr
    constructor <;> linarith only [E.1,E.2,H,u,w,show 0 ≤ loss T*ε*L by positivity]
  rw [square_distance,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _)
    ((norm_nonneg _).trans u))]
  apply le_trans (mul_le_mul (show ‖critical i c‖ + R ≤ 5*T*L by linarith only [J,a])
    M (abs_nonneg _) (by positivity))
  unfold cost
  linarith only [show 0 ≤ T*ε*L^2 by positivity]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
