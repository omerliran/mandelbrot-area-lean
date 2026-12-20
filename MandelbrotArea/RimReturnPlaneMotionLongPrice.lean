module

public import MandelbrotArea.RimReturnPlaneMotionLongSpeed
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
# An arbitrary-depth preimage and an earlier visit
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
/-- A collision cost independent of the period of the earlier visit
and the depth of the preimage. -/
@[expose] public def longCost (H B K : ℝ) :=
  H * ((Punctures.cost (2*H) B * Span.thickness H + 2) *
    widthCost H (Punctures.cost (2*H) B) * K^2)

public lemma long_pos (t : 1 ≤ H) (b₀ : 1 ≤ B) (p : 0 < K) : 0 < longCost H B K := by
  have y := one_pos.trans_le t
  have J := one_pos.trans_le (Punctures.cost_one b₀ (2*H))
  have Q := one_pos.trans_le (Punctures.cost_one le_rfl (2*H))
  have G := Span.thickness_pos t
  unfold longCost widthCost
  positivity

public theorem long_price (basis : Nearest c R k Y) (s : c ∉ attracting)
    (q : 0 < D) (v : r+D ≤ R) (t : 1 ≤ H) (e : r ≤ H*D)
    (h : dist a c + 2*D ≤ r) (l : i ≤ k) (b₀ : 1 ≤ B)
    (w : Pull c R (m+1) Z) (g : ‖Z c‖^2 ≤ B*dist (Y c) c)
    (u : Z a = critical i a) (L : ‖mulAt a (Z a) (m+1)‖ ≤ K) :
    FirstHit a (i+(m+1)) ∧ dist a c * ‖centerDerivative a (i+(m+1))‖ ≤ longCost H B K := by
  have C : Punctures.Core c R r D (2*H) := ⟨q,by linarith only [v],by linarith only [e]⟩
  have U : a ∈ closedBall c r := mem_closedBall.mpr (by linarith only [h,q])
  have E := C.inside U
  have V : dyn a i ≠ 0 := dyn_before_return fun j p ↦
    basis.free _ E _ (Nat.lt_succ_of_le (p.le.trans l))
  have F := first_at_meeting E w V u.symm
  have J := Punctures.cost_one b₀ (2*H)
  have A := root_height basis C w (dist_nonneg.trans (mem_closedBall.mp U)) U b₀ g
  rw [u] at A
  have G := width_bound basis s q v t e (by linarith only [h,q]) l J A
  have S : ball a D ⊆ ball c R := ball_subset_ball' (by
    linarith only [h,q,v,dist_comm a c])
  have W : Pull a D (m+1) Z := ⟨w.ana.mono S,fun x m ↦ w.ends _ (S m)⟩
  have X := center_price q W u F (long_speed basis s q v t e h l b₀ w g u)
  have M := Span.thickness_pos t
  have j := one_pos.trans_le J
  have O := mul_le_mul_of_nonneg_left G
    (by positivity : 0 ≤ Punctures.cost (2*H) B * Span.thickness H + 2)
  have L₀ := X.trans (mul_le_mul O (pow_le_pow_left₀ (norm_nonneg _) L 2) (sq_nonneg _)
    (le_trans (by positivity) O))
  refine ⟨F,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left L₀ (zero_le_one.trans t))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mem_closedBall.mp U).trans e) (norm_nonneg _)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
