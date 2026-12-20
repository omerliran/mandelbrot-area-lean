module

public import MandelbrotArea.RimReturnPlaneMotionLongPrice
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
# No intersection of the earlier orbit with a long controlled preimage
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
/-- In the absence of coverage a controlled preimage, even one of
arbitrary depth, eventually avoids the entire earlier critical orbit
on each compact subdisk. The threshold is independent of the depth. -/
public theorem long_free (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (v : 1 ≤ A) (p : 0 < K)
    (q : 0 < α) (o : α < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ {R : ℝ} {m : ℕ} {Z : ℂ → ℂ},
      Shielded c k B → 0 < R → Schottky.clear c R (k+1) →
      0 < m → Pull c R m Z → Ramified.Slow c (Z c) m K A →
      ‖Z c‖ ≤ T * ‖critical k c‖ →
      ∀ a ∈ closedBall c (α*R), ∀ i ≤ k, critical i a ≠ Z a := by
  let H := 8/(1-α)
  have J := sub_pos.mpr o
  have h : 1 ≤ H := (le_div_iff₀ J).mpr (by linarith only [q])
  have h₀ := zero_le_one.trans h
  obtain ⟨M,_,M₀,_,F⟩ := Ramified.travel h₀ p v
  have b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b₀
  filter_upwards [late_center f (long_pos h b M₀)] with k X
  intro R m Z y w l g z d u a e i i₀ j
  obtain ⟨Y,V⟩ := Span.nearest w l
  let D := (1-α)*R/8
  have C : 0 < D := by unfold D; positivity
  have E : R = H*D := by unfold H D; field_simp
  have L : α*R+7*D ≤ R := by unfold D; linarith only [mul_pos J w]
  have W := (F s.exceptional_mem.2 g z C L E.le d.2.1 d.2.2 e).2
  have Q : ‖Z c‖^2 ≤ T^2*B*dist (Y c) c := by
    obtain ⟨n,n₀,N⟩ := V.member
    apply (pow_le_pow_left₀ (norm_nonneg _) u 2).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (y _ n₀ _ N) (sq_nonneg _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  obtain ⟨P,S⟩ := long_price V s.exceptional_mem.2 C (r:=R-D)
    (by linarith) h (by linarith only [E,C]) (by linarith only [mem_closedBall.mp e,C,L])
    i₀ b z Q j.symm W
  have I : a ∈ ball c R := mem_ball.mpr (by linarith only [C,L,mem_closedBall.mp e])
  have N : k < i+(m+1) :=
    lt_of_not_ge fun r ↦ l a I _ (Nat.lt_succ_of_le r) P.hit
  exact (X N.le P).not_ge S

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
