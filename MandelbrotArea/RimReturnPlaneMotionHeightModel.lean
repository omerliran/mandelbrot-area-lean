module

public import MandelbrotArea.RimReturnPlaneMotionNeutralRate
public import MandelbrotArea.BranchHarnack
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Uniform upper and lower control of strong models
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}

open Powers (model model_analytic)
open Punctures.Contacts

/-- Uniform model bound throughout any fixed fraction of the disk. -/
public lemma model_cost (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T)
    (g : Shielded c k B) (l : i ≤ k) (p : ‖Moment.point c k i‖ ≤ T)
    (x : 0 < r) (y : r < 1) (v : a ∈ ball c (r*proximity c k)) :
    ‖model i a‖ ≤ freeCost (2/(1-r)) (T^2*B) := by
  have r₀ := proximity_pos s.exceptional_mem.2 k
  obtain ⟨Y,G⟩ := Span.nearest r₀ (gap_clear _ _)
  have W := norm_pos_iff.mpr (s.no_center k)
  rw [Moment.point,norm_div,div_le_iff₀ W] at p
  have C : 1 ≤ T^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b₀
  have L : ‖critical i c‖^2 ≤ T^2*B*dist (Y c) c := by
    obtain ⟨m,u₀,X⟩ := G.member
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) p 2)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (g _ u₀ _ X) (sq_nonneg _)
  have J := sub_pos.mpr y
  let D := (1-r)/2*proximity c k
  have P : 0 < D := by unfold D; positivity
  have E : 2/(1-r)*D = proximity c k := by unfold D; field_simp
  apply Powers.model_size
  apply G.free_dynamic s.exceptional_mem.2 P (r:=proximity c k-D)
    (by linarith) ((le_div_iff₀ J).mpr (by linarith only [x])) (by linarith only [E,P]) _ l C L
  unfold D
  linarith only [mem_ball.mp v]

public lemma inverse_height (w : AnalyticOnNhd ℂ f (ball c R)) (p : 0 < R)
    (u : ∀ y ∈ ball c R, f y ≠ 0)
    (b : ∀ y ∈ ball c R, ‖f y‖ ≤ M) (m : 0 < M)
    (e : 0 < η) (v : η ≤ ‖f c‖) (x : a ∈ ball c R)
    (g : dist c a ≤ T*(R-dist c a)) :
    ‖f a‖⁻¹ ≤ Real.exp (2*Real.log (M/η+1)*T) * η⁻¹ := by
  have H (y : ℂ) (l : y ∈ ball c R) : 1 ≤ M*‖f⁻¹ y‖ := by
    rw [Pi.inv_apply,norm_inv,← div_eq_mul_inv,one_le_div (norm_pos_iff.mpr (u _ l))]
    exact b _ l
  have A : M*‖f⁻¹ c‖ ≤ M/η+1 := by
    rw [Pi.inv_apply,norm_inv,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left m.le e v).trans (le_add_of_nonneg_right one_pos.le)
  have C := Contacts.harnack p m (lt_add_of_pos_left _ (div_pos m e)) (w.inv u) H A x g
  rw [Pi.inv_apply,norm_inv,Pi.inv_apply,norm_inv] at C
  have L := one_div_le_one_div_of_le e v
  rw [one_div,one_div] at L
  exact C.trans (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
