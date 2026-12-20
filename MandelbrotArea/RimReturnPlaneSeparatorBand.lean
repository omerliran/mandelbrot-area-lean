module

public import MandelbrotArea.RimReturnPlaneSeparatorVacant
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
# Dyadic scales and powers of the return radius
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

/-- Band number j corresponds to (2^(-j-1), 2^(-j)]. -/
@[expose] public def band (j : ℕ) (r : ℝ) := (2:ℝ)^j*r ≤ 1 ∧ 1 < (2:ℝ)^(j+1)*r

public lemma eventual_band (s : InfiniteReturns c) {P : ℕ → Prop}
    (g : ∀ᶠ k : ℕ in atTop, P k) :
    ∀ᶠ j : ℕ in atTop, ∀ k, band j ‖critical k c‖ → P k := by
  obtain ⟨n,H⟩ := eventually_atTop.mp g
  obtain ⟨i,_,V⟩ := (Finset.range (n+1)).exists_min_image
    (fun i ↦ ‖critical i c‖) (Finset.nonempty_range_add_one)
  have o := norm_pos_iff.mpr (s.no_center i)
  obtain ⟨m,J⟩ := pow_unbounded_of_one_lt (1/‖critical i c‖) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop m] with j u k F
  apply H k
  by_contra! y
  exact ((div_lt_iff₀ o).mp J).not_ge ((mul_le_mul (pow_le_pow_right₀ (by norm_num) u)
    (V k (Finset.mem_range.mpr (by omega))) o.le (by positivity)).trans F.1)

public lemma band_far {g : ℕ} (x : band i R) (y : band j r) (p : 0 < r)
    (e : C ≤ (2:ℝ)^g) (l : i+(g+1) ≤ j) : C*r < R := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℝ)^(i+1) by positivity)
  apply lt_of_le_of_lt _ x.2
  calc
    _ ≤ 2^(i+1)*(2^g*r) := by gcongr
    _ = 2^(i+1+g)*r := by rw [← mul_assoc,← pow_add]
    _ ≤ 2^j*r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) p.le
    _ ≤ 1 := y.1

public lemma band_power (x : band i R) (y : band j r)
    (q : 0 ≤ R) (l : j ≤ i*N) : R^N ≤ 2*r := by
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^j by positivity)
  calc
    _ ≤ 2^(i*N)*R^N := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l)
      (pow_nonneg q N)
    _ = (2^i*R)^N := by rw [mul_pow,pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) x.1
    _ ≤ 2^j*(2*r) := by simpa only [pow_succ,mul_assoc] using y.2.le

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
