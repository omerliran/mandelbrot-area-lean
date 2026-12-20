module

public import MandelbrotArea.RimReturnPlaneSeparatorRepeated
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
# Uniform arithmetic progressions on the parameter disk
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

variable {y₁ : ι → ℕ × ℂ}

/-- The estimates for every fixed number of passes are simultaneous
on the parameter disk. The constant for further passes is uniform. -/
public theorem Matching.repeated (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
    (f : ¬Ample c ∨ ∀ n : ℕ, ∀ᶠ v in l, I₀ v + n*(y₁ v).1 ≤ κ₀ v)
    (p : 0 < β) (q : β < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ N : ℕ, ∀ᶠ v in l,
      Repeated c (κ₀ v) (I₀ v) (y₁ v).1 N β ε γ := by
  obtain ⟨σ₁,g⟩ := hw.guarded f
  have s := hw.infinite
  obtain ⟨γ,o,G⟩ := g.growing s p q
  refine ⟨γ,o,?_⟩
  intro ε u N
  let L := N+1
  have t : 0 < L := Nat.succ_pos _
  have a : 0 < (L:ℝ) := by exact_mod_cast t
  let d := min (γ/(L:ℝ)^2) (ε/(2*(L:ℝ)))
  have d₀ : 0 < d := by unfold d; positivity
  have r : (L:ℝ)^2*d ≤ γ := (le_div_iff₀' (by positivity)).mp (min_le_left ..)
  have e : 2*(L:ℝ)*d ≤ ε := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  have U := g.upper_slope s (hw.neutral g) p q
    (show 0 < 1/(4*(L:ℝ)) by positivity)
  filter_upwards [hw.quiet f p q u N,g.step,G,U,g.flat s p q d₀]
    with v V S H Y F
  refine ⟨V,σ₁ v,S.2,?_⟩
  intro a₀ A
  have W : ValidPasses a₀ (I₀ v) (y₁ v).1 (σ₁ v) γ := by
    intro n y j
    have E := H a₀ A (d:=y) j
    simp only [Nat.add_sub_cancel_left] at E
    exact E
  have D := F a₀ A
  rw [relative_at_one S.1.le] at D
  have P := Y a₀ A
  rw [Nat.add_sub_cancel_left] at P
  refine ⟨W,?_⟩
  intro j J K
  have n : j ≤ L := K.trans (Nat.le_succ _)
  apply ((W t D r P).1 _ J n).trans
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast n) (by norm_num)) d₀.le) e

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
