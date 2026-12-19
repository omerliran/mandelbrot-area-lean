module

public import MandelbrotArea.RimReturnPlaneFlightShort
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
# Each persistent failed radius must pass through a limit contact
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
variable {allowed : ℕ → ℕ → Prop}

public lemma radius (L : Ultrafilter ι) (s : InfiniteReturns c)
    (p : 0 < δ) (a : Tendsto r₁ (L:Filter ι) (𝓝 0))
    (k : ∀ i, 0 < r₁ i) (b : Tendsto V₁ (L:Filter ι) (𝓝 x))
    (H : ∀ᶠ i in (L:Filter ι), ∃ z ∈ sphere (V₁ i) t, Room c (κ₀ i) allowed z δ ∧ ¬Good c (κ₀ i) allowed z (r₁ i)) :
    ∃ z : ℂ, δ/8 ≤ ‖z‖ ∧ ‖z‖ ≤ 1/δ ∧ dist z x = t ∧
      contact (L:Filter ι) c κ₀ allowed (δ/8) z := by
  let Q := fun i ↦ r₁ i ≤ δ/4 ∧ ∃ z ∈ sphere (V₁ i) t, Room c (κ₀ i) allowed z δ ∧ ¬Good c (κ₀ i) allowed z (r₁ i)
  have E : ∀ᶠ i in (L:Filter ι), Q i := (a.eventually (ge_mem_nhds (by positivity))).and H
  have P (i) : ∃ z x y : ℂ, ‖z‖ ≤ 1/δ ∧ (Q i → δ ≤ ‖z‖ ∧ dist z (V₁ i) = t ∧
      dist z x ≤ r₁ i ∧ dist z y ≤ r₁ i ∧ Leg c (κ₀ i) allowed (δ/8) x y) := by
    by_cases h : Q i
    · obtain ⟨e,z,w,M,v⟩ := h
      have f := mem_sphere.mp w
      obtain ⟨x,y,u⟩ := failed s p (k i) e M v
      exact ⟨z,x,y,M.2.1,fun _ ↦ ⟨M.1,f,u⟩⟩
    exact ⟨0,0,0,by rw [norm_zero];positivity,fun q ↦ (h q).elim⟩
  choose Z X Y r g using P
  obtain ⟨z,u⟩ := Univalent.cluster L Z r
  have D := E.mono fun i e ↦ g i e
  have Q₀ : δ ≤ ‖z‖ := ge_of_tendsto u.norm (D.mono fun _ h ↦ h.1)
  refine ⟨z,by linarith only [Q₀,p],le_of_tendsto u.norm (Eventually.of_forall r),
    tendsto_nhds_unique (u.dist b) (tendsto_const_nhds.congr' (D.mono fun _ e ↦ e.2.1.symm)),
    X,Y,?_,?_,D.mono fun _ e ↦ e.2.2.2.2⟩
  · exact u.congr_dist (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (D.mono fun _ e ↦ e.2.2.1) a)
  exact u.congr_dist (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (D.mono fun _ e ↦ e.2.2.2.1) a)

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
