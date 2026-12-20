module

public import MandelbrotArea.RimReturnPlaneMotionUnit
public import MandelbrotArea.RimReturnPlaneMotionMobile
public import MandelbrotArea.RimReturnPlaneMotionPrice
public import MandelbrotArea.RimReturnPlaneMotionIntercept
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
# A center with controlled cost at a long return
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

/-- The contribution of a long expanding stay is bounded once
the number of passes is fixed. No prior upper bound on its period
relative to the original shielded time is needed. -/
public theorem affordable (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T)
    (y : Shielded c k B) (z : Revisit c k i j T η ε)
    (p : 0 < r) (w : r ≤ 1) (m₀ : 2 ≤ M) (k₀ : 0 < K)
    (e : 0 < R) (e₀ : 2*R ≤ proximity c k) (e₁ : 2*R ≤ d*proximity c k)
    (f : Mobile c k i m (r/4) d C Y)
    (b : ∀ a ∈ ball c (2*R), ∀ x ∈ closedBall (1:ℂ) (2*r), ‖relativeMap a i j x‖ ≤ M)
    (h : ∀ a ∈ closedBall c R, Stretch (relativeMap a i j) 1 (2*r) L K)
    (o : ∀ a ∈ closedBall c R, r + dist (relativeMap a i j 1) 1 < L*r)
    (g : ∀ a ∈ sphere c R, θ ≤ dist (relativeMap a i j 1) 1)
    (u : 2*r < L^n*θ)
    (l : ∀ v ≤ n+1, dist (sample i j v c) 1 ≤ r/4) :
    ∃ a, FirstHit a (i+(n+1)*(j-i)+m) ∧ dist a c * ‖centerDerivative a (i+(n+1)*(j-i)+m)‖ ≤
      price (freeCost 3 (T^2*B)) K C M r (n+1) := by
  have v := z.first.le.trans z.last
  have O := gap_clear c k
  have J := ball_subset_ball (x:=c) e₀
  have A : closedBall c R ⊆ ball c (2*R) := closedBall_subset_ball (by linarith only [e])
  have E (a : ℂ) (x : a ∈ ball c (2*R)) := O a (J x) i (Nat.lt_succ_of_le v)
  have Q (a : ℂ) (x : a ∈ ball c (2*R)) := sample_zero (E a x) j
  have S (a : ℂ) (x : a ∈ ball c (2*R)) := sample_next (E a x) j
  have T₀ (k : ℕ) : AnalyticOnNhd ℂ (sample i j k) (ball c (2*R)) :=
    (ratio_analytic O v _).mono J
  have P : ball c (2*R) ⊆ ball c (2*(d*proximity c k)) := ball_subset_ball
    (by linarith only [e,e₁])
  have F := f.root
  have D : AnalyticOnNhd ℂ (fun a ↦ Y a / critical i a) (ball c (2*R)) :=
    fun a x ↦ (F.ana a (P x)).fun_div ((critical_entire i).analyticAt a) (E a x)
  have W : ball c (2*R) ⊆ closedBall c (d*proximity c k) :=
    (ball_subset_ball e₁).trans ball_subset_closedBall
  have X (a : ℂ) (x : a ∈ ball c (2*R)) := f.close a (W x)
  obtain ⟨a,a₀,N,G⟩ := intercept p e h o g u (Z₁:=sample i j)
    (fun k _ ↦ (T₀ k).mono A) (fun a x ↦ Q a (A x)) (fun a x ↦ S a (A x))
    l (D.mono A) (fun a x ↦ X a (A x))
  have H := stable_cost p w m₀ e a₀ b Q S T₀ G D X
  have U := mem_closedBall.mp a₀
  have V : dyn a i ≠ 0 := dyn_before_return
    fun k l ↦ O a (J (A a₀)) k (Nat.lt_succ_of_le (l.le.trans v))
  exact ⟨a,priced_meeting (E a (A a₀)) V p k₀ (h a a₀) G (P (A a₀)) F N
    (unit_cost s b₀ t y v z.bounded (by linarith only [U,e₀])) (f.slope a (W (A a₀)))
    ((mul_le_mul_of_nonneg_right U (norm_nonneg _)).trans H)⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
