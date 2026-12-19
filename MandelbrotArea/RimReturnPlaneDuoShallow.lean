module

public import MandelbrotArea.RimReturnPlaneDuoRetarget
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
# Every visit at a fixed precritical depth shadows a prefix post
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- A shallow bounded visit cannot be delayed by an arbitrarily large
multiple of the lag. The depth A may be much larger than the original B. -/
public theorem short_shallow (a : 1 ≤ A) (v : 1 ≤ M) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, ∃ N : ℕ, 0 < d ∧ ∀ {c : ℂ} {k n i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Revisit c k i j T η ε → 0 < ε → ε ≤ d → k ≤ n →
      WideFlat.Shield c n ‖critical k c‖ A →
      ‖critical n c‖ ≤ M*‖critical k c‖ → n < i + N*(j-i) := by
  let K := A*Rescaling.Span.scaleCost
  have h : 1 ≤ K := one_le_mul_of_one_le_of_one_le a Rescaling.Span.scale_one
  have p := one_pos.trans_le h
  obtain ⟨d,N,q,F⟩ := fixed_spacing (one_le_mul_of_one_le_of_one_le (one_le_pow₀ v (n:=2)) a)
    (one_le_mul_of_one_le_of_one_le t h) e
  refine ⟨d/K,N,by positivity,?_⟩
  intro c k n i j ε s r u w l y z
  exact F s (later_shield y z) (r.retarget (norm_pos_iff.mpr (s.no_center k))
    (norm_pos_iff.mpr (s.no_center n)) l (zero_le_one.trans t) u.le
    (y.lower s.exceptional_mem.2 a le_rfl)) (mul_pos u p) ((le_div_iff₀ p).mp w)

/-- For every fixed depth and size, all the corresponding posts are
within O(ε) of a prefix post in relative distance. -/
public theorem shallow_shadow (b : 1 ≤ B) (a : 1 ≤ A) (v : 1 ≤ M)
    (t : 1 ≤ T) (e : 0 < η) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {c : ℂ} {k n i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → WideFlat.Shield c n ‖critical k c‖ A →
      ‖critical n c‖ ≤ M*‖critical k c‖ →
      ∃ w ≤ k, dist (Moment.point c k n) (Moment.point c k w) ≤ C*ε*‖Moment.point c k n‖ := by
  obtain ⟨d,N,p,H⟩ := short_shallow a v t e
  obtain ⟨L,y,W⟩ := horizon b t e
  let C := L^(N+1)
  have u : 0 < C := pow_pos (zero_lt_one.trans y) _
  refine ⟨min d (1/C),C,lt_min p (one_div_pos.mpr u),u,?_⟩
  intro c k n i j ε s h r z q Y Z
  apply W (m:=N) s h r z
  · rw [mul_comm]
    exact (le_div_iff₀ u).mp (q.trans (min_le_right _ _))
  by_cases l : k ≤ n
  · have G := H s r z (q.trans (min_le_left _ _)) l Y Z
    have F := r.first.le.trans r.last
    have P := Nat.mul_le_mul_left N (show j-i ≤ k+1-i from
      Nat.sub_le_sub_right (r.last.trans k.le_succ) _)
    omega
  omega

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
