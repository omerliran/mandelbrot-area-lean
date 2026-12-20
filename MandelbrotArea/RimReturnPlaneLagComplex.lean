module

public import MandelbrotArea.RimReturnPlaneLagActual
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
# A complex multiplier estimate without a guided chart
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

open Sweep.NearlyNeutral
variable {l₀ b₁ l₁ : ℕ}

/-- At each sufficiently weak visit before a strong endpoint a
shorter period from a bounded list has complex multiplier close to
one. Both visits may be arbitrarily late. -/
public theorem complex_period (t : 1 ≤ T) (g : 0 < η) :
    ∃ κ : ℝ, ∃ N : ℕ, 0 < κ ∧ κ < 1 ∧
    (∀ {c : ℂ} {k : ℕ} {L : ℝ}, Base c k L → InfiniteReturns c →
        (periods c k L κ).card < N) ∧
    ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ {c : ℂ} {k n l : ℕ} {L : ℝ},
        Base c k L → InfiniteReturns c → 0 < l → l ≤ n → n ≤ k →
        dist (critical n c) c ≤ T*L^2 → η ≤ ‖dyn c n‖ →
        dist (critical l c) c ≤ T*L^2 → ‖dyn c l‖ ≤ θ →
        ∃ q ∈ periods c k L κ, q < l ∧ b*q ≤ l ∧
          ∃ z : ℂ, Cycle c z q ε ∧ dist z (critical l c) < ε*L^2 ∧
            dist (mulAt c z q) 1 < ε := by
  obtain ⟨κ,N,p,r,U,G⟩ := flexible t
  refine ⟨κ,N,p,r,U,?_⟩
  intro b ε e
  obtain ⟨_,_,F⟩ := direction_at t g
  obtain ⟨μ,J,v,a,H⟩ := F (T+1) _ (half_pos e)
  have W (α : ℝ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      (0 < α → α ≤ 1 → ∀ {c x : ℂ} {i k m : ℕ} {L κ : ℝ},
       Base c k L → InfiniteReturns c → Balanced c k i m L (T+1) κ d α →
       dist (critical m c) x ≤ d*L^2 → dist (mulAt c (critical m c) (i-m)) 1 < ε/2 →
       ∃ z : ℂ, Cycle c z (i-m) ε ∧ dist z x < ε*L^2 ∧
         dist (mulAt c z (i-m)) 1 < ε) := by
    by_cases u : 0 < α ∧ α ≤ 1
    · obtain ⟨d,D,x,B⟩ := actual_cycle t u.1 u.2 e
      exact ⟨d,D,x,fun _ _ ↦ B⟩
    exact ⟨1,one_pos,le_rfl,fun A B ↦ (u ⟨A,B⟩).elim⟩
  choose d D _ R using W
  obtain ⟨θ,u,K⟩ := G (fun α ↦ min (μ*α) (d α))
    (fun α h y ↦ ⟨lt_min (mul_pos v h) (D α),(min_le_left ..).trans
      ((mul_le_of_le_one_right v.le y).trans a)⟩) (max b J)
  refine ⟨θ,u,?_⟩
  intro c k n l L B s O L₁ A Y E Z T₀
  obtain ⟨α,h,y,i,j,X,m,P,V⟩ := K B s O (by omega) T₀ Z
  have M := P.start
  have I := P.stop
  have Q (a : ℕ) (x : a ≤ max b J) : a*(i-m) ≤ l :=
    (Nat.mul_le_mul x (Nat.sub_le ..)).trans X
  have V₀ := H h y B s (by omega) A (by omega) Y E (P.mono (min_le_left ..))
    (by rw [Nat.mul_comm]; exact (Q _ (le_max_right ..)).trans (by omega))
  exact ⟨i-m,mem_periods.mpr P.label,by omega,Q _ (le_max_left ..),
    R α h y B s (P.mono (min_le_right ..))
      (V.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg L))) V₀.1⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
