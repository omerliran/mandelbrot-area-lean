module

public import MandelbrotArea.RimReturnPlaneMotionEnd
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
# A distance test at an expanding revisit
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

open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The distance estimate starts at the second visit, even if the
original shielded time was later. -/
public theorem second_distance (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (f : ¬Ample c) (m : ℕ) (h : 0 < α) (q : α < 1) :
    ∀ᶠ v in (L:Filter ι), ∀ n ≤ κ₀ v + m*(κ₀ v+1-I₀ v),
      α*proximity c (J₁ v) ≤ proximity c n := by
  obtain ⟨A,A₀,H⟩ := second_end s b₀ t w
  obtain ⟨d,N,d₀,G⟩ := fixed_spacing b₀ t e
  have P := retain_distance L s (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t) b₀)
    A₀ e H f (N+m*N) h q
  filter_upwards [w d d₀,P] with v y z n l
  have V := G s y.1 y.2 d₀ le_rfl
  have U := y.2.first
  have D := Nat.mul_le_mul_left N (show J₁ v - I₀ v ≤ J₁ v+1-I₀ v by omega)
  have E : κ₀ v+1-I₀ v ≤ N*(J₁ v+1-I₀ v) := by omega
  apply z
  rw [Nat.add_mul,Nat.mul_assoc m]
  have W := Nat.mul_le_mul_left m E
  omega

/-- A test using only distances to centers at strong revisits.
The time interval may include any fixed multiple of the remaining
prefix after the first visit. -/
public theorem gain_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (m : ℕ) (h : 0 < α) (q : α < 1)
    (g : ∃ᶠ v in (L:Filter ι), ∃ n ≤ κ₀ v + m*(κ₀ v+1-I₀ v),
      proximity c n ≤ α*proximity c (J₁ v)) : Ample c := by
  by_contra f
  obtain ⟨r,u,y⟩ := exists_between q
  obtain ⟨v,⟨n,o,j⟩,k⟩ :=
    (g.and_eventually (second_distance L s b₀ t e w f m (h.trans u) y)).exists
  exact (mul_lt_mul_of_pos_right u (proximity_pos s.exceptional_mem.2 (J₁ v))).not_ge
    ((k n o).trans j)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
