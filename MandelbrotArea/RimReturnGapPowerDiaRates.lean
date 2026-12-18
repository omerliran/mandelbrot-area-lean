module

public import MandelbrotArea.RimReturnGapPowerDiaBook
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Derivative and displacement bounds for the assigned return branch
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Diameter
open Contact
variable {N : ℕ}

public lemma Window.slope (h : Window c 0 i m R δ g) (d : 0 < δ) (l : m ≤ i) :
    ‖dyn c i‖ * ‖deriv g (coord 0 R (critical i c))‖ = R*‖dyn c (i-m)‖ := by
  have z := h.chart.slope (coord_inside h.chart.pos _ (mem_ball.mpr
    (show dist (critical i c) 0 < R by linarith only [h.endpt,mul_pos d h.chart.pos])))
  rw [h.base] at z
  rw [Visits.chain_rule (Nat.sub_le i m),Nat.sub_sub_self l,norm_mul,mul_right_comm,z]

public theorem rates (d : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {i m : ℕ} {R : ℝ}, Arrow c i m R δ →
      ‖dyn c m‖*‖dyn c (i-m)‖ ≤ C*‖dyn c i‖ ∧
      ‖dyn c i‖ ≤ C*‖dyn c m‖*‖dyn c (i-m)‖ ∧
      dist (critical (i-m) c) c*‖dyn c m‖ ≤ 2*C*R := by
  obtain ⟨C,p,W⟩ := transport d
  refine ⟨C,p,?_⟩
  rintro c i m R ⟨l,g,Y,Z⟩
  let v := coord 0 R (critical i c)
  let u := coord 0 R (critical m c)
  have r := Y.chart.pos
  have a : ‖v‖ ≤ 1-δ := coordinate r Y.endpt
  have b : ‖u‖ ≤ 1-δ := coordinate r Z.endpt
  have A : ‖dyn c i‖*‖deriv g v‖ = R*‖dyn c (i-m)‖ := Y.slope d l
  have B : ‖dyn c m‖*‖deriv g u‖ = R := by
    have t := Z.slope d le_rfl
    rwa [Nat.sub_self,show dyn c 0 = 1 by rfl,norm_one,mul_one] at t
  have S : 0 ≤ ‖dyn c i‖*‖dyn c m‖ := by positivity
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ r
    linarith only [mul_le_mul_of_nonneg_right (W Y.chart.ana Y.chart.inj a b) S,
      congrArg (fun x ↦ x*‖dyn c m‖) A,congrArg (fun x ↦ C*x*‖dyn c i‖) B]
  · apply le_of_mul_le_mul_left _ r
    linarith only [mul_le_mul_of_nonneg_right (W Y.chart.ana Y.chart.inj b a) S,
      congrArg (fun x ↦ C*x*‖dyn c m‖) A,congrArg (fun x ↦ x*‖dyn c i‖) B]
  have T : dist (g v) (g u) ≤ C*‖deriv g u‖*dist v u := by
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_closedBall (0:ℂ) (1-δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z f ↦ (Y.chart.ana _ (closedBall_subset_ball (show 1-δ < 1 by
        linarith only [d]) f)).differentiableAt)
      (fun _ f ↦ W Y.chart.ana Y.chart.inj (mem_closedBall_zero_iff.mp f) b)
      (mem_closedBall_zero_iff.mpr b) (mem_closedBall_zero_iff.mpr a)
  rw [show g v = _ from Y.base,show g u = _ from Z.base,Nat.sub_self,show critical 0 c=c by rfl] at T
  have V : dist v u ≤ 2 := by
    have f := dist_triangle v 0 u
    rw [dist_zero_right,dist_zero_left] at f
    linarith only [f,a,b,d]
  have Q := (mul_le_mul_of_nonneg_left V (mul_nonneg p.le (norm_nonneg (deriv g u))))
  linarith only [mul_le_mul_of_nonneg_right (T.trans Q) (norm_nonneg (dyn c m)),
    congrArg (fun x ↦ C*x) B]

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
