module

public import MandelbrotArea.RimReturnPlaneSeparatorMatchedSlope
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
# Logarithmic derivative rigidity at a matched lag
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

public lemma shift_identity (s : InfiniteReturns c) (i q : ℕ) :
    mulAt c (critical (i+1) c) q =
      deriv ((quad c)^[q]) (critical i c) * relativeMap c i (i+q) 1 := by
  have H := dyn_add c (i+1) q
  rw [← Nat.add_assoc,dyn_succ,dyn_add c i q,dyn_succ,Nat.add_comm q i] at H
  have P := s.no_center i
  have W := (no_short_of_out s.exceptional_mem.2 i).nonzero
  rw [relative_at_one (Nat.le_add_right ..)]
  have J : mulAt c (critical (i+1) c) q = deriv ((quad c)^[q]) (critical (i+1) c) :=
    (state _ _ _).2.deriv.symm
  rw [J]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero P) W)
  rw [← H]
  field_simp

namespace GuardedLag
variable {σ₁ : ι → ℂ}
public theorem at_base (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c) :
    Tendsto (fun v ↦ ‖relativeMap c (I₀ v) (J₁ v) 1‖) l (𝓝 1) := by
  have H : Tendsto (fun v ↦ σ₁ v * relativeMap c (I₀ v) (J₁ v) 1) l (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε u
    filter_upwards [w.flat s (by norm_num : (0:ℝ)<1/2) (by norm_num) (half_pos u)] with v f
    exact lt_of_le_of_lt (f _ (mem_closedBall_self
      (mul_nonneg (by norm_num) (proximity_pos s.exceptional_mem.2 _).le))) (half_lt_self u)
  have G := H.norm
  rw [norm_one] at G
  apply G.congr'
  filter_upwards [w.step] with v g
  rw [norm_mul,unit_sign g.2,one_mul]

end GuardedLag
namespace Matching
variable (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
include hw

public theorem neutral {σ₁ : ι → ℂ}
    (g : GuardedLag l c κ₀ I₀ (fun v ↦ I₀ v + (y₁ v).1) σ₁) :
    Tendsto (fun v ↦ ‖deriv ((quad c)^[I₀ v+(y₁ v).1-I₀ v]) (critical (I₀ v) c)‖)
      l (𝓝 1) := by
  have W := hw.shifted.div (g.at_base hw.infinite) one_ne_zero
  rw [div_one] at W
  apply W.congr'
  filter_upwards with v
  rw [Pi.div_apply,Nat.add_sub_cancel_left,shift_identity hw.infinite,norm_mul,mul_div_cancel_right₀]
  rw [relative_at_one (Nat.le_add_right ..)]
  exact norm_ne_zero_iff.mpr (div_ne_zero (hw.infinite.no_center _) (hw.infinite.no_center _))

public theorem rate
    (f : ¬Ample c ∨ ∀ n : ℕ, ∀ᶠ v in l, I₀ v + n*(y₁ v).1 ≤ κ₀ v) :
    Tendsto (fun v ↦ proximity c (κ₀ v) *
      ‖Prefix.rate c (I₀ v) - Prefix.rate c (I₀ v + (y₁ v).1)‖) l (𝓝 0) := by
  obtain ⟨σ₁,g⟩ := hw.guarded f
  exact g.neutral_rate hw.infinite (hw.neutral g)

end Matching

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
