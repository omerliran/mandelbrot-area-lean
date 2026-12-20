module

public import MandelbrotArea.RimReturnPlaneSeparatorFastPeak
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
# Power separation for every earlier shielded return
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

/-- At a late shielded return, radii of shielded visits in the
logarithmic initial segment are larger than any fixed constant
times any prescribed positive integral root of the terminal radius. -/
public theorem power_separation (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 1 ≤ K) (l : 1 < L) (A : ℝ) (m : 0 < M) (e : 0 < N) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ h, L^h*‖critical k c‖ ≤ A →
      ∀ j ≤ h, Shielded c j K → M*‖critical k c‖ < ‖critical j c‖^N := by
  obtain ⟨u,v,q,x⟩ := exists_pow_btwn e.ne' l (one_pos.trans l)
  have w : 1 < u := by
    by_contra! H
    exact q.not_ge (pow_le_one₀ v.le H)
  obtain ⟨n,G⟩ := eventually_atTop.mp (subexponential s f p w (max 1 (M*A)))
  obtain ⟨i,_,V⟩ := (Finset.range (n+1)).exists_min_image
    (fun i ↦ ‖critical i c‖^N) (Finset.nonempty_range_add_one)
  have y := pow_pos (norm_pos_iff.mpr (s.no_center i)) N
  filter_upwards [Span.Retreat.shrinking s b (half_pos (div_pos y m))] with k R F h D j J P
  by_cases U : n ≤ j
  · have B₀ := G j U P
    have Z := (le_max_left ..).trans B₀.le
    have Z₁ := (le_max_right ..).trans_lt B₀
    have Z₂ := le_self_pow₀ Z e.ne'
    rw [mul_pow,← pow_mul, Nat.mul_comm, pow_mul] at Z₂
    have E := (pow_le_pow_left₀ (pow_nonneg v.le N) x.le j).trans
      (pow_le_pow_right₀ l.le J)
    have Q := mul_le_mul_of_nonneg_right E (pow_nonneg (norm_nonneg (critical j c)) N)
    apply lt_of_mul_lt_mul_left _ (pow_nonneg (one_pos.trans l).le h)
    linarith only [mul_le_mul_of_nonneg_left D m.le,Z₁,Z₂,Q]
  exact lt_of_lt_of_le ((lt_div_iff₀' m).mp ((R F).trans_lt (half_lt_self (div_pos y m)))) (V j (Finset.mem_range.mpr (by omega)))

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
