module

public import MandelbrotArea.RimReturnPlaneSeparatorTradeRadius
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
# Avoiding a preimage even when its derivative grows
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

namespace Compensation
open MandelbrotArea.Periods.Renorm.Visits.Rescaling.Span.Powers (model model_analytic)
open Real (log)

/-- A moving preimage cannot meet the indicated visit on the
smaller parameter disk, even with an unbounded return derivative. -/
public theorem free (s₀ : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < α) (q : α < 1)
    (n : 2*(1+α)^2 < (N:ℝ)*(1-α)^2) (K : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ {i j : ℕ} {Z : ℂ → ℂ},
      Shielded c k B → i ≤ k → ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < j → j ≤ k+1 → Schottky.Pull c (proximity c k) j Z →
      ‖Z c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖*‖mulAt c (Z c) j‖^N ≤ K →
      ∀ a ∈ closedBall c (α*proximity c k), critical i a ≠ Z a := by
  obtain ⟨M,m₀,F⟩ := full_travel s₀ b t p q n K
  let H := 8/(1-α)
  have J := sub_pos.mpr q
  have h : 1 ≤ H := (le_div_iff₀ J).mpr (by linarith only [p])
  have y := one_pos.trans_le h
  have B₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b
  have A := one_pos.trans_le (Punctures.cost_one B₁ (2*H))
  have G := Span.thickness_pos h
  have O : 0 < H*((Punctures.cost (2*H) (T^2*B)*Span.thickness H + 2)*M) := by positivity
  filter_upwards [late_center f O] with k X
  intro i j Z Y l r g d W u v a e z
  let R := proximity c k
  have w : 0 < R := proximity_pos s₀.exceptional_mem.2 k
  have U : Schottky.clear c R (k+1) := gap_clear _ _
  obtain ⟨L,V⟩ := Span.nearest w U
  let D := (1-α)*R/8
  have C : 0 < D := by unfold D; positivity
  have E : R = H*D := by unfold H D; field_simp
  have B₀ : α*R+7*D ≤ R := by unfold D; linarith only [mul_pos J w]
  have Q : ‖Z c‖^2 ≤ T^2*B*dist (L c) c := by
    obtain ⟨n,n₀,P⟩ := V.member
    apply (pow_le_pow_left₀ (norm_nonneg _) u 2).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Y _ n₀ _ P) (sq_nonneg _)
  have S := F Y l r g d W u v a e
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  change a ∈ closedBall c (α*R) at e
  obtain ⟨P,D₀⟩ := price V s₀.exceptional_mem.2 C (r:=R-D)
    (by linarith) h (by linarith only [E,C]) (by linarith only [mem_closedBall.mp e,C,B₀])
    l B₁ W Q z.symm S
  have I : a ∈ ball c R := mem_ball.mpr (by linarith only [C,B₀,mem_closedBall.mp e])
  have N₀ : k < i+(j+1) :=
    lt_of_not_ge fun r ↦ U a I _ (Nat.lt_succ_of_le r) P.hit
  exact (X N₀.le P).not_ge D₀

end Compensation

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
