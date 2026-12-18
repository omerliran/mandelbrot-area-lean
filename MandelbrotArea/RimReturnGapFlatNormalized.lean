module

public import MandelbrotArea.RimReturnGapFlatFloor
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
# A uniform bound for the relative derivative in a moving phase disk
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def size (i : ℕ) (a y x : ℂ) :=
  ((quad a)^[i] x)^2 / (y-a)

@[expose] public def speed (i : ℕ) (a y x : ℂ) :=
  mulAt a x i * (y-a) / ((quad a)^[i] x)

public lemma size_eq (i : ℕ) (a y x : ℂ) :
    ‖size i a y x‖ = ‖(quad a)^[i] x‖^2 / dist y a := by
  rw [size,norm_div,norm_pow,dist_eq_norm]

public lemma speed_eq (i : ℕ) (a y x : ℂ) :
    ‖speed i a y x‖ = ‖mulAt a x i‖ * dist y a / ‖(quad a)^[i] x‖ := by
  rw [speed,norm_div,norm_mul,dist_eq_norm]

public lemma analytic_weight (u : AnalyticOnNhd ℂ f S) (v : AnalyticOnNhd ℂ g S) (i : ℕ) :
    AnalyticOnNhd ℂ (fun t ↦ mulAt (f t) (g t) i) S := by
  induction i with
  | zero => exact analyticOnNhd_const
  | succ i ih =>
    simp only [mulAt_step]
    exact (analyticOnNhd_const.mul (Rescaling.analytic_iterates u v i)).mul ih

public theorem Vacant.estimate (h : Vacant c k R A d Y) (l : i < k)
    (u : a ∈ ball c R) (m : dist x a ≤ 2*d*dist (Y a) a) :
    1 < (2048*A)*‖size i a (Y a) x‖ ∧ speed i a (Y a) x ≠ 0 ∧
    ‖speed i a (Y a) x‖ ≤ (4/d)*Real.log ((2048*A)*‖size i a (Y a) x‖) := by
  have t := dist_pos.mpr (h.ne _ u)
  have p := h.cost
  have s := h.pos
  have b := mul_pos s t
  have q : dist x a < 4*d*dist (Y a) a := by linarith only [m,b]
  have J := h.omits l u q
  rw [size_eq,← mul_div_assoc,one_lt_div t]
  refine ⟨h.floor l u q,div_ne_zero (mul_ne_zero (h.slope l u q)
    (sub_ne_zero.mpr (h.ne _ u))) J,?_⟩
  have w := derivative_log b (show 0 < (2048*A)/dist (Y a) a by positivity)
    ((iterate_entire a i).mono (subset_univ _)) (x:=x) (by
      intro z v
      rw [div_mul_eq_mul_div,one_lt_div t]
      exact h.floor l u (by linarith only [dist_triangle z x a,m,mem_ball.mp v,b]))
  rw [div_mul_eq_mul_div,(state a x i).2.deriv] at w
  rw [speed_eq,div_le_iff₀ (norm_pos_iff.mpr J),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ s]
  exact le_of_eq_of_le (by ring : ‖mulAt a x i‖ * dist (Y a) a * d =
    d * dist (Y a) a * ‖mulAt a x i‖) w

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
