module

public import MandelbrotArea.RimReturnPlaneSeparatorPowerSeparation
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
# A gap between return radii at every short forward drop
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

/-- A forward drop excludes all larger shielded radii from a
whole interval. Its lower endpoint is fixed before choosing any
power or the base that determines the logarithmic time window. -/
public theorem vacant (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (p : 1 ≤ K) (d₀ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ}, 1 < L → ∀ (A M : ℝ), 0 < M → ∀ N : ℕ, 0 < N →
      ∀ᶠ k : ℕ in atTop, Shielded c k B → ∀ n, L^(n-k)*‖critical k c‖ ≤ A →
        (1+δ)*proximity c n ≤ proximity c k → ∀ j, Shielded c j K →
          C*‖critical k c‖ < ‖critical j c‖ → M*‖critical k c‖ < ‖critical j c‖^N := by
  obtain ⟨T,t,H⟩ := early_root s b d₀
  have z := one_le_mul_of_one_le_of_one_le p t
  refine ⟨K*T,z,?_⟩
  intro L l A M m N P
  filter_upwards [power_separation s f b p l A m P,subexponential s f b l A]
    with k F X w n D G j J V
  have r := norm_pos_iff.mpr (s.no_center k)
  have v : n-k < k := by
    by_contra! q
    exact (X w).not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l.le q) r.le).trans D)
  obtain ⟨i,I,y,Y,U⟩ := H w (by omega) G
  have o : j < i := by
    by_contra! q
    have e := (J i q y Y).trans (mul_le_mul_of_nonneg_left U (zero_le_one.trans p))
    have a := pow_lt_pow_left₀ V (mul_nonneg (zero_le_one.trans z) r.le) (by decide : 2 ≠ 0)
    rw [mul_pow] at a
    linarith only [a,e,mul_le_mul_of_nonneg_right (le_self_pow₀ z (by decide : 2 ≠ 0))
      (sq_nonneg ‖critical k c‖)]
  exact F w (n-k) D j (o.trans I).le J

public theorem vacant_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (p : 1 ≤ K) (d₀ : 0 < δ)
    (g : ∀ C : ℝ, 1 ≤ C → ∃ L A M : ℝ, 1 < L ∧ 0 < M ∧ ∃ N : ℕ, 0 < N ∧
      ∃ᶠ k in atTop, Shielded c k B ∧ ∃ n, L^(n-k)*‖critical k c‖ ≤ A ∧
        (1+δ)*proximity c n ≤ proximity c k ∧ ∃ j, Shielded c j K ∧
          C*‖critical k c‖ < ‖critical j c‖ ∧ ‖critical j c‖^N ≤ M*‖critical k c‖) :
    Ample c := by
  by_contra f
  obtain ⟨C,a,H⟩ := vacant s f b p d₀
  obtain ⟨L,A,M,l,m,N,e,G⟩ := g C a
  obtain ⟨_,⟨h,n,D,Y,j,J,U,V⟩,Q⟩ := (G.and_eventually (H l A M m N e)).exists
  exact (Q h n D Y j J U).not_ge V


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
