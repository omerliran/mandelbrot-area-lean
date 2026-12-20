module

public import MandelbrotArea.RimReturnPlaneSeparatorLagFlat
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
# Excluding contracting signed lags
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

namespace GuardedLag
variable {σ₁ : ι → ℂ}

public lemma signed_map (h : o ^ 2 = 1) (i₀ : i < j) (a z : ℂ) :
    relativeMap a i j (o*z) = relativeMap a i j z := by
  unfold relativeMap
  rw [mul_left_comm (critical i a) o,signed_iter h (Nat.sub_pos_of_lt i₀)]

public lemma signed_power (h : o ^ 2 = 1) (i₀ : i < j) (a z : ℂ) (p : 0 < m) :
    (fun w ↦ o * relativeMap a i j w)^[m] z = o * (relativeMap a i j)^[m] z := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases t : m = 0
    · subst m
      simp
    rw [iterate_succ_apply',iterate_succ_apply',ih (by omega),signed_map h i₀]

public theorem exterior (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : 0 < δ) (v : δ < 1) :
    ∀ᶠ i in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ i)),
      1-δ < ‖deriv ((quad a)^[J₁ i-I₀ i]) (critical (I₀ i) a)‖ := by
  obtain ⟨r,M,o,a,H⟩ := w.family s p q
  obtain ⟨ρ,b,ρ₀,b₁,F⟩ := trap_radius o a u v
  obtain ⟨m,Y⟩ := w.shared s p q ρ₀
  obtain ⟨β₁,x,y⟩ := exists_between q
  filter_upwards [H,Y,w.flat s p q b₁,w.step,w.room _ (p.trans x) y 1]
    with i G U X g t a₁ h
  have E := t _ ((slice_core s (κ₀ i) x).inside h) (I₀ i) (by omega)
  have A : AnalyticOnNhd ℂ (relativeMap a₁ (I₀ i) (J₁ i)) (ball 1 r) := by
    intro z _
    have T₀ : AnalyticAt ℂ (fun b ↦ critical (I₀ i) a₁ * b) z :=
      analyticAt_const.fun_mul analyticAt_id
    exact ((iterate_entire a₁ (J₁ i-I₀ i) _ (mem_univ _)).comp T₀).div analyticAt_const E
  obtain ⟨n,n₀,_,V⟩ := U
  obtain ⟨z,Z,B₁,_⟩ := V _ h
  have K := F (n:=n) (f:=fun w ↦ σ₁ i * relativeMap a₁ (I₀ i) (J₁ i) w) (fun y l₁ ↦ analyticAt_const.mul (A y l₁)) (fun y l₁ ↦ by
      rw [norm_mul,unit_sign g.2,one_mul];exact G _ h y l₁)
    (X _ h) ⟨_,mem_closedBall.mpr B₁,by
      rw [signed_power g.2 g.1 _ _ n₀,relative_iterate E,Z,zero_div,mul_zero]⟩
  rw [deriv_const_mul _ ((A _ (mem_ball_self o)).differentiableAt),relative_center E,
    norm_mul,unit_sign g.2,one_mul] at K
  exact K

end GuardedLag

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
