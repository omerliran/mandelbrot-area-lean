module

public import MandelbrotArea.RimReturnPlaneSeparatorDropPeak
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
# Early orbit exclusion for all logarithmic windows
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

/-- Every initial critical value stays outside a fixed multiple
of the return radius throughout a logarithmic time window. -/
public theorem remote (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (l : 1 < L) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ h, L^h*‖critical k c‖ ≤ C →
      h < k ∧ ∀ m < h, T*‖critical k c‖ < ‖critical m c‖ := by
  have p := one_pos.trans_le t
  have v := one_pos.trans l
  have g : 1 ≤ T^2*B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b
  obtain ⟨n,W⟩ := eventually_atTop.mp (subexponential s f g l (T*C))
  obtain ⟨n₀,_,M₀⟩ := (Finset.range (n+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_add_one)
  have x := norm_pos_iff.mpr (s.no_center n₀)
  filter_upwards [Span.Retreat.shrinking s b (half_pos (div_pos x p)),subexponential s f b l C]
    with k F R y h D
  have H : h < k := by
    by_contra! e
    exact (R y).not_ge ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ l.le e) (norm_nonneg _)).trans D)
  refine ⟨H,?_⟩
  intro m M
  by_contra! O
  have U : n ≤ m := by
    by_contra! e
    have d := M₀ m (Finset.mem_range.mpr (by omega))
    exact (d.trans O).not_gt ((lt_div_iff₀' p).mp ((F y).trans_lt (half_lt_self (div_pos x p))))
  have A₁ := W m U (Subperiod.inherited y (by omega) O)
  have A₂ := mul_le_mul (pow_le_pow_right₀ l.le M.le) O (norm_nonneg _) (pow_nonneg v.le h)
  linarith only [A₁,A₂,mul_le_mul_of_nonneg_left D p.le]

public lemma Peak.mono (h : Peak c i T) (p : 0 < A) (l : A ≤ T) : Peak c i A := by
  have w := pow_le_pow_left₀ p.le l 2
  refine ⟨h.positive,?_,(mul_le_mul_of_nonneg_right w (norm_nonneg _)).trans h.small,
    l.trans_lt h.large,?_⟩
  · obtain ⟨y,Z,H⟩ := h.isolated
    exact ⟨y,Z,fun _ I _ V Q ↦ (mul_le_mul_of_nonneg_right w dist_nonneg).trans_lt (H _ I _ V Q)⟩
  exact fun j q ↦ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right l (norm_nonneg _)) (norm_nonneg _)).trans_lt (h.record j q)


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
