module

public import MandelbrotArea.RimReturnPlaneSeparatorRemote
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
# Exponential growth restricted to isolated records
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

/-- A fixed relative decrease within logarithmic time requires
exponential growth along arbitrarily sharp isolated records.
There is no growth hypothesis on the rest of the orbit. -/
public theorem fast_peak (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (d₀ : 0 < δ) (l : 1 < L) (A : ℝ) (t : 0 < T) (p : 0 ≤ K) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, L^(n-k)*‖critical k c‖ ≤ A →
      (1+δ)*proximity c n ≤ proximity c k →
      ∃ i < n-k, N ≤ i ∧ Peak c i T ∧ T < ‖critical k c‖*‖dyn c i‖ ∧
        K*L^i < ‖dyn c i‖ := by
  let U := max (max 32 T) (max (K*A) ((4:ℝ)^N))
  have o : 32 ≤ U := (le_max_left ..).trans (le_max_left ..)
  have v : T ≤ U := (le_max_right ..).trans (le_max_left ..)
  have y : K*A ≤ U := (le_max_left ..).trans (le_max_right ..)
  have x : (4:ℝ)^N ≤ U := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨C,_,G⟩ := drop_or_peak s b d₀
  obtain ⟨R,η,r,_,H⟩ := G U o
  filter_upwards [remote s f b r l A] with k F h n D V
  obtain ⟨m,M⟩ := F h (n-k) D
  rcases H h (show n ≤ 2*k by omega) V with ⟨j,J,P,_⟩|⟨i,I,Q,W,_⟩
  · exact ((M j J).not_ge P).elim
  have q : N ≤ i := by
    by_contra! Z
    have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show i+1 ≤ N by omega)
    exact Q.large.not_ge ((Dirichlet.estimates s.exceptional_mem.1 (i+1)).1.trans (z.trans x))
  refine ⟨i,I,q,Q.mono t v,v.trans_lt W,?_⟩
  apply lt_of_mul_lt_mul_left _ (norm_nonneg (critical k c))
  have P := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l.le I.le) (norm_nonneg _)).trans D
  exact (show ‖critical k c‖*(K*L^i) ≤ K*A by
    linarith only [mul_le_mul_of_nonneg_left P p]).trans_lt (y.trans_lt W)

public theorem peak_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (d₀ : 0 < δ)
    (l : 1 < L) (t : 0 < T) (p : 0 ≤ K)
    (g : ∀ᶠ i in atTop, Peak c i T → ‖dyn c i‖ ≤ K*L^i)
    (w : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n, L^(n-k)*‖critical k c‖ ≤ A ∧
      (1+δ)*proximity c n ≤ proximity c k) : Ample c := by
  by_contra f
  obtain ⟨N,F⟩ := eventually_atTop.mp g
  obtain ⟨_,⟨h,n,D,V⟩,J⟩ := (w.and_eventually (fast_peak s f b d₀ l A t p N)).exists
  obtain ⟨i,_,I,Q,_,H⟩ := J h n D V
  exact H.not_ge (F i I Q)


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
