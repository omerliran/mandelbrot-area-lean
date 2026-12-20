module

public import MandelbrotArea.RimReturnPlaneSeparatorUniversal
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
# A common tolerance for all pairs and all return times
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

/-- A single tolerance works simultaneously for every pair in the
orbit up to the shielded return, including the return itself. -/
public theorem uniform_flat (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (q : α < 1) (u : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {k i j : ℕ}, Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      dist (critical j c) (critical i c) ≤ d*‖critical k c‖ →
      proximity c k * ‖velocity c j - velocity c i‖ < ε ∧
      ∀ a ∈ closedBall c (α*proximity c k), dist 1 (critical j a / critical i a) < ε := by
  by_contra! H
  let d := fun n : ℕ ↦ 1/((n:ℝ)+1)
  choose κ I J A W V P E U using fun n : ℕ ↦ H (d n) (by unfold d;positivity)
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have F : Tendsto d (L:Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have R (δ : ℝ) (p : 0 < δ) : ∀ᶠ n in (L:Filter ℕ), Shielded c (κ n) B ∧
      Revisit c (κ n) (I n) (J n) (T+1) 0 δ := by
    filter_upwards [F.eventually (gt_mem_nhds p),F.eventually (gt_mem_nhds one_pos)] with n h g
    have Y := norm_pos_iff.mpr (s.no_center (κ n))
    refine ⟨A n,W n,V n,norm_nonneg _,?_,?_,?_⟩
    · rw [Moment.point,norm_div,div_le_iff₀ Y]
      linarith only [P n,Y]
    · rw [Moment.point,norm_div,div_le_iff₀ Y]
      have Z := E n
      rw [dist_eq_norm] at Z
      linarith only [P n,Z,mul_lt_mul_of_pos_right g Y,
        norm_sub_norm_le (critical (J n) c) (critical (I n) c)]
    · rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ Y]
      exact (E n).trans (mul_le_mul_of_nonneg_right h.le Y.le)
  have t₀ : 1 ≤ T+1 := by linarith only [t]
  have D := all_velocity L s f b t₀ R
  have M := tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball |>.mp
    (all_flat L s f b t₀ R) _ (closedBall_subset_ball q) (isCompact_closedBall _ _)
  obtain ⟨n,j,h⟩ := ((D.eventually (gt_mem_nhds u)).and
    (Metric.tendstoUniformlyOn_iff.mp M ε u)).exists
  obtain ⟨a,m,X⟩ := U n j
  have r := proximity_pos s.exceptional_mem.2 (κ n)
  let z := (a-c)/(proximity c (κ n):ℂ)
  have g : z ∈ closedBall (0:ℂ) α := by
    rw [mem_closedBall,dist_zero_right]
    unfold z
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg r.le,div_le_iff₀ r,← dist_eq_norm]
    exact mem_closedBall.mp m
  have l : atScale c (κ n) z = a := by
    have v : (proximity c (κ n):ℂ) ≠ 0 := by exact_mod_cast r.ne'
    unfold z
    rw [atScale,mul_div_cancel₀ _ v,add_sub_cancel]
  have Z := h z g
  rw [relativeVisit,l] at Z
  exact X.not_gt Z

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
