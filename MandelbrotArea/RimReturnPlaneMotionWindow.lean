module

public import MandelbrotArea.RimReturnPlaneMotionExtend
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
# Distance to all centers through a fixed multiple of the remaining time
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

public lemma distance_lower (w : Schottky.clear c R (n+1)) : R ≤ proximity c n := by
  by_contra! z
  let G := Contacts.closest c n
  have H : period G ≤ n+1 := (closest_spec c n).1
  have A : (central G).val ∈ ball c R := by
    rw [mem_ball,dist_comm]
    exact z
  exact w _ A _ (by omega : period G-1 < n+1) (central_hit G).hit

/-- A fixed fraction of the nearest center distance survives all
fixed multiples of the remaining time, even without velocity control. -/
public theorem parameter_window (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {c : ℂ} {k i j n : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → n ≤ k+m*(k+1-i) → d*proximity c k ≤ proximity c n := by
  obtain ⟨δ,N,p,F⟩ := fixed_spacing b₀ t e
  obtain ⟨d,q,h,G⟩ := parameter_lags b₀ t e (m*N)
  refine ⟨min δ d,lt_min p q,(min_le_right ..).trans h,?_⟩
  intro c k i j n ε s w z a l v
  have P := proximity_pos s.exceptional_mem.2 k
  have H := F s w z a (l.trans (min_le_left ..))
  have J := G s w z (l.trans (min_le_right ..)) P (gap_clear _ _)
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right δ d) P.le)
  apply (distance_lower J).trans
  apply proximity_mono c
  rw [Nat.mul_assoc]
  exact v.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

public theorem parameter_multiple (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m N : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → k+1 ≤ N*(k+1-i) →
      d*proximity c k ≤ proximity c (k+m*(k+1)) := by
  obtain ⟨d,p,_,G⟩ := parameter_window b₀ t e (m*N)
  refine ⟨d,p,?_⟩
  intro c k i j ε s w z a l v
  apply G s w z a l
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ v) _

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
