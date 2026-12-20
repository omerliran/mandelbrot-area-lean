module

public import MandelbrotArea.RimReturnPlaneMotionRetain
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
# Moving a slow preimage of zero over a disk of controlled relative radius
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

/-- A holomorphic preimage of zero available beyond the boundary of
the parameter disk where both estimates are required. -/
public structure Mobile (c : ℂ) (k i h : ℕ) (θ d C : ℝ) (Y : ℂ → ℂ) : Prop where
  positive : 0 < h
  root : Pull c (2*(d*proximity c k)) h Y
  close : ∀ a ∈ closedBall c (d*proximity c k), dist (Y a / critical i a) 1 ≤ θ
  slope : ∀ a ∈ closedBall c (d*proximity c k), ‖mulAt a (Y a) h‖ ≤ C

public theorem mobile_of_slow (m : ℕ) (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (p : 0 < θ) (q : θ ≤ 1) (k₀ : 0 < K) (a₀ : 1 ≤ A) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧ ∀ {c x : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → ε ≤ d →
      0 < m → Ramified.Slow c x (m*(j-i)) K A →
      dist x (critical i c) ≤ θ/2*‖critical i c‖ →
      ∃ Y, Mobile c k i (m*(j-i)) θ d C Y := by
  obtain ⟨C,_,Q,_,G⟩ := Ramified.travel (by norm_num : (0:ℝ) ≤ 16) k₀ a₀
  obtain ⟨α,u,H,F⟩ := retain p q
  obtain ⟨δ,r,J,W⟩ := parameter_lags b₀ t e m
  have v : α*δ ≤ δ := mul_le_of_le_one_left r.le (by linarith only [H])
  refine ⟨α*δ,C,mul_pos u r,(mul_le_of_le_one_right u.le J).trans H,Q,?_⟩
  intro c x k i j ε s y z w m₀ X l
  let R := δ*proximity c k
  have P := proximity_pos s.exceptional_mem.2 k
  have L : 0 < R := mul_pos r P
  have E := W s y z (w.trans v) P (gap_clear _ _)
  have n := Nat.mul_pos m₀ (Nat.sub_pos_of_lt z.first)
  have B₁ := z.first.le.trans z.last
  obtain ⟨Y,b,j₀⟩ := Punctures.extend E (mem_ball_self L) (by omega) X.1
  rw [← j₀] at X l
  have D : 2*(α*R) ≤ R := by linarith only [mul_le_mul_of_nonneg_right H L.le,L]
  refine ⟨Y,?_⟩
  have I : α*δ*proximity c k = α*R := mul_assoc _ _ _
  constructor
  · exact n
  · rw [I]
    exact ⟨b.ana.mono (ball_subset_ball D),fun x h ↦ b.ends _ (ball_subset_ball D h)⟩
  · rw [I]
    intro a t
    exact F L E n (by omega) b l (mem_closedBall.mp t)
  · rw [I]
    intro a t
    apply (G s.exceptional_mem.2 n b (show 0 < R/16 by positivity)
      (r:=α*R) _ _ X.2.1 X.2.2 t).2
    · change α*R+7*(R/16) ≤ R
      linarith only [D,L]
    change R ≤ 16*(R/16)
    linarith

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
