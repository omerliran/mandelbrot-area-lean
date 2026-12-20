module

public import MandelbrotArea.RimReturnPlaneOrderedNeighborhood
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
# Bounded total displacement under all successive shortenings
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
public theorem descent (s : InfiniteReturns c)
    (u : ∀ x ∈ closedBall o (2049*d), ∀ r : ℝ, 0 < r → r ≤ d → Works c k x r α N)
    (v : 0 < n) (p : 0 < r) (a : r ≤ d)
    (m : (quad c)^[n] z = y) (w : Continuation.Avoid c (critical k c) z n α)
    (e : dist y (critical k c*o) + 2048*(‖critical k c‖*r) ≤ 2049*(‖critical k c‖*d))
    (l : blocked c z y n (‖critical k c‖*r)) :
    ∃ j ≤ n, ∃ x : ℂ, ∃ t : ℝ, 0 < t ∧ t ≤ r ∧
      dist x (critical k c*o) ≤ 2049*(‖critical k c‖*d) ∧
      obstruction c (critical k c) z x j t α N := by
  induction n using Nat.strong_induction_on generalizing r y with
  | h n ih =>
    have q := norm_pos_iff.mpr (s.no_center k)
    have Z := mul_pos q p
    have E : dist y (critical k c*o) ≤ 2049*(‖critical k c‖*d) := by
      linarith only [e,Z]
    have G : y/critical k c ∈ closedBall o (2049*d) := by
      rw [mem_closedBall,Plane.shifted (s.no_center k),div_le_iff₀ q]
      linarith only [E]
    have T := u _ G r p a
    have W : y ∈ closedBall (critical k c*(y/critical k c)) (‖critical k c‖*r) := by
      rw [mul_div_cancel₀ _ (s.no_center k)]
      exact mem_closedBall_self Z.le
    rcases select_visits s T v m W w p l with U|⟨i,K,b⟩
    · exact ⟨n,le_rfl,y,r,p,le_rfl,E,v,m,w,l,U⟩
    obtain ⟨f,g,h⟩ := Finset.mem_filter.mp K
    have j := Finset.mem_range.mp f
    rw [mul_div_assoc] at b
    have M : dist ((quad c)^[i] z) (critical k c*o) + 2048*(‖critical k c‖*(r/2)) ≤
        2049*(‖critical k c‖*d) := by
      linarith only [e,mem_ball.mp h,dist_triangle ((quad c)^[i] z) y (critical k c*o)]
    obtain ⟨m,m₀,x,t,t₀,t₁,F,H⟩ := ih i j g (half_pos p) ((half_le_self p.le).trans a)
      rfl (fun k m ↦ w k (m.trans j)) M b
    exact ⟨m,m₀.trans j.le,x,t,t₀,t₁.trans (half_le_self p.le),F,H⟩

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
