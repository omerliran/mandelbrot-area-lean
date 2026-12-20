module

public import MandelbrotArea.RimReturnPlaneSeparatorShared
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
# Uniform estimates for signed returns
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

public theorem flat (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : 0 < ε) :
    ∀ᶠ v in l, ∀ a ∈ closedBall c (α*proximity c (κ₀ v)),
      dist (σ₁ v * relativeMap a (I₀ v) (J₁ v) 1) 1 ≤ ε := by
  obtain ⟨η,t,F⟩ := close_quotient u
  obtain ⟨M,H⟩ := w.shared s p q t
  filter_upwards [H,w.step] with v g b a A
  obtain ⟨m,_,_,Y⟩ := g
  obtain ⟨z,_,X,V⟩ := Y _ A
  rw [relative_at_one b.1.le,← mul_div_assoc,dist_comm]
  exact (F _ _ z X V).le

public lemma sign_bound (h : o^2 = 1) (z : ℂ) (u : dist (o*z) 1 ≤ 1) :
    ‖z‖ ≤ 2 := by
  have e := dist_triangle (o*z) 1 0
  rw [dist_zero_right,dist_zero_right,norm_one,norm_mul,unit_sign h,one_mul] at e
  linarith only [u,e]

public lemma bounded_from {b : ℂ}
    (l : i < j) (u : critical i a ≠ 0) (e : 1 ≤ K)
    (p : 0 < m) (Y : (quad a)^[m] b = 0)
    (x : dist (b/critical i a) 1 ≤ 1/4)
    (v : ‖relativeMap a i j 1‖ ≤ 2)
    (f : ∀ d, 0 < d → d ≤ j-i+m → ∀ y, (quad a)^[d] y = 0 →
      ‖critical i a‖ ≤ K*dist (critical i a) y)
    (g : z ∈ closedBall (1:ℂ) (1/K/2)) :
    ‖relativeMap a i j z‖ ≤ Punctures.cost 2 4 * 4 := by
  have Q := norm_pos_iff.mpr u
  have A : dist b (critical i a) ≤ 1/4*‖critical i a‖ := by
    rw [← div_le_iff₀ Q,← scale_dist,div_self u]
    exact x
  have B : ‖critical j a‖ ≤ 2*‖critical i a‖ := by
    rwa [relative_at_one l.le,norm_div,div_le_iff₀ Q] at v
  have I := dist_triangle (critical i a) b 0
  have J := dist_triangle b (critical i a) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (critical i a)] at I
  rw [dist_zero_right,dist_zero_right] at J
  exact relative_bound u e l Y p (norm_pos_iff.mp (by linarith only [I,A,Q])) f
    (by norm_num) (by linarith only [I,A,B,Q]) (by linarith only [J,A,Q]) g


public theorem family (w : GuardedLag l c κ₀ I₀ J₁ σ₁) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ v in l,
      ∀ a ∈ closedBall c (α*proximity c (κ₀ v)), ∀ z ∈ ball (1:ℂ) r,
        ‖relativeMap a (I₀ v) (J₁ v) z‖ ≤ M := by
  obtain ⟨β₁,x,y⟩ := exists_between q
  obtain ⟨M,G⟩ := w.shared s p q (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨K,k,F⟩ := w.separate (M+1)
  let H := 2*α/(β₁-α)
  have A := one_pos.trans_le (Punctures.cost_one k H)
  have B₁ := one_pos.trans_le (Punctures.cost_one (by norm_num : (1:ℝ) ≤ 4) 2)
  refine ⟨1/Punctures.cost H K/2,Punctures.cost 2 4*4,by positivity,by positivity,?_⟩
  filter_upwards [G,w.step,w.room _ (p.trans x) y (M+1),F,w.flat s p q one_pos]
    with v V g J D O a o z Z
  obtain ⟨m,m₀,m₁,U⟩ := V
  obtain ⟨b,X,W,_⟩ := U _ o
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C := slice_core s (κ₀ v) x
  have N := J _ (C.inside o) (I₀ v) (by omega)
  apply bounded_from g.1 N (Punctures.cost_one k H)
    (Nat.mul_pos m₀ (Nat.sub_pos_of_lt g.1)) X W
    (sign_bound g.2 _ (O _ o)) _ (ball_subset_closedBall Z)
  intro n n₀ e b Y₁
  apply moved_separation J (mul_pos p S).le C o k
    (fun d w ↦ D d (by omega)) n₀ _ Y₁
  have L := Nat.mul_le_mul_right (J₁ v-I₀ v) m₁
  rw [Nat.add_mul,one_mul]
  omega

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
