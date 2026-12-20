module

public import MandelbrotArea.RimReturnPlaneSeparatorBand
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
# Two-sided control throughout a block of scales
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

namespace Scale

@[expose] public def occupied (c : ℂ) (B : ℝ) (i : ℕ) : Prop :=
  ∃ k, Shielded c k B ∧ band i ‖critical k c‖

/-- A single change of distance, in either direction, suffices to
make a band exceptional. -/
@[expose] public def bad (c : ℂ) (B L A δ : ℝ) (j : ℕ) : Prop :=
  ∃ k, Shielded c k B ∧ band j ‖critical k c‖ ∧ ∃ n,
    L^((k-n)+(n-k))*‖critical k c‖ ≤ A ∧
    ((1+δ)*proximity c n ≤ proximity c k ∨ (1+δ)*proximity c k ≤ proximity c n)

public lemma bad.occupied (g : bad c B L A δ j) : Scale.occupied c B j := by
  obtain ⟨k,h,y,_⟩ := g
  exact ⟨k,h,y⟩

/-- A single occupied band excludes every exceptional band
after a fixed number of bands, up to any fixed multiple of the
first band index. The additive constant is independent of that
multiple and of the time window. -/
public theorem after_occupied (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 1 ≤ K) (d₀ : 0 < δ) :
    ∃ g : ℕ, 0 < g ∧ ∀ {L : ℝ}, 1 < L → ∀ (A : ℝ) (N : ℕ), 0 < N →
      ∀ᶠ j : ℕ in atTop, bad c B L A δ j → ∀ i, occupied c K i →
        i+g ≤ j → i*N < j := by
  obtain ⟨C,_,H⟩ := vacant s f b p d₀
  obtain ⟨g,v⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨g+1,Nat.succ_pos _,?_⟩
  intro L l A N e
  have V := H l A 2 (by norm_num) N e
  have G := Separator.logarithmic s f b d₀ l A
  filter_upwards [eventual_band s V,eventual_band s G] with j y z h i X J
  obtain ⟨k,F,W,n,D,U⟩ := h
  obtain ⟨m,Y,Q⟩ := X
  rcases U with E|E
  · have x := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l.le
      (Nat.le_add_left (n-k) (k-n))) (norm_nonneg _)).trans D
    have r := norm_pos_iff.mpr (s.no_center k)
    exact lt_of_not_ge (fun P ↦ (y k W F n x E m Y (band_far Q W r v.le J)).not_ge
      (band_power Q W (norm_nonneg _) P))
  · have x := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l.le
      (Nat.le_add_right (k-n) (n-k))) (norm_nonneg _)).trans D
    exact ((z k W F n x).not_ge E).elim

end Scale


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
