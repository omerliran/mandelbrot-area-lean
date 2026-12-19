module

public import MandelbrotArea.RimReturnPlaneTaylorGrowth
public import MandelbrotArea.RimReturnPlaneTaylorMatrix
public import MandelbrotArea.SurgeryFlightDeltaRoot
public import MandelbrotArea.SurgeryFlightResponseRate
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
# An estimate of the entire differential for nearby orbit values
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
/-- The parameter terms cancel when the relative velocity equals
a multiple of the logarithmic derivative at the terminal time. -/
@[expose] public def response (c : ℂ) (k i j : ℕ) (a : ℂ) (b : ℕ → ℂ) (z : ℂ) :=
  corrected c k (Ratio.field c i) (velocity c i) z -
  corrected c k (Ratio.field c j) (velocity c j) z -
  a * corrected c k (form c k b) (rate c k) z

public lemma respond (Ω : Source c k r ρ A B δ) (l : i ≤ k) (w : j ≤ k)
    (q : Chain c k β₀) (a : ℂ) (N : ℕ) :
    Tame c k (response c k i j a β₀) N ((2+‖a‖)*allowance c k A N) := by
  rw [add_mul,two_mul]
  exact ((simple Ω l N).sub (simple Ω w N)).sub ((double Ω le_rfl q N).scalar a)

@[expose] public def fraction (c : ℂ) (i j : ℕ) :=
  ‖critical i c-critical j c‖/‖critical i c‖

public lemma testing (Ω : Source c k r ρ A B δ) (l : i ≤ k) (w : j ≤ k)
    (q : Chain c k β₀) (u : 0 < δ) (e : 1 ≤ R)
    (J : fraction c i j ≤ 1/2) (v : velocity c i - velocity c j = a*rate c k) :
    ∃ F, Budget c 0 F (40*π*Real.sqrt (fraction c i j)+
      ‖a‖*max 1 (FlightCut.cap (FlightResponse.slice A R) δ)) ∧
      ∀ z, TestedOn c k R z → zoom (critical k c) F z = response c k i j a β₀ z := by
  obtain ⟨p,y⟩ := FlightResponse.slice_pos Ω.norm e
  have T := (FlightResponse.allowance Ω.norm e p y).1
  have b := norm_pos_iff.mpr (Ω.returns.no_center i)
  have L : ‖critical i c-critical j c‖ ≤ ‖critical i c‖/2 := by
    linarith only [(div_le_iff₀ b).mp J]
  have D := (FlightDelta.budget q l w L).subtract (FlightCut.budget Ω p T u q) a
  rw [← Prefix.rate_eq q,v,sub_self] at D
  have t : 0 ≤ fraction c i j := by unfold fraction; positivity
  have U := FlightDelta.root t (J.trans (by norm_num))
  refine ⟨_,D.increase (add_le_add U (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (norm_nonneg _))),?_⟩
  intro z m
  simp only [response,corrected,zoom]
  rw [FlightResponse.adjusted_eq Ω e p y m le_rfl β₀]
  simp only [div_eq_mul_inv]
  linear_combination -(critical k c*z⁻¹)*v

public theorem velocity_estimate (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (A : ℝ) (u : 0 < δ) (N : ℕ) (m : 1 ≤ M) (j₀ : 0 < ε) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {k i j : ℕ} {a : ℂ} {β₀ : ℕ → ℂ} {x y : ℝ}, ‖critical k c‖ < r →
      Source c k x y A B δ → i ≤ k → j ≤ k → Chain c k β₀ →
      fraction c i j ≤ 1/2 → velocity c i - velocity c j = a*rate c k →
      ∀ z, TestedOn c k M z →
      ‖response c k i j a β₀ z‖ ≤ max (C*(Real.sqrt (fraction c i j)+‖a‖))
        (ε*((2+‖a‖)*allowance c k A N)) := by
  obtain ⟨r,R,p,q,D⟩ := estimate s v b N m j₀
  let T := max 1 (FlightCut.cap (FlightResponse.slice A R) δ)
  have e : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  have L := m.trans q
  have i := one_pos.trans_le L
  refine ⟨r,R*(40*π+T),p,by positivity,?_⟩
  intro k i j a β₀ x y h Ω l w g J W z Z
  obtain ⟨F,f,H⟩ := testing Ω l w g u L J W
  have Q : 0 ≤ 40*π*Real.sqrt (fraction c i j)+‖a‖*T := by positivity
  have K := D h Ω.shield f Q (le_refl 0) (respond Ω l w g a N)
    (fun z m ↦ by rw [H z m,sub_self,norm_zero]) z Z
  rw [add_zero] at K
  apply K.trans
  apply max_le_max _ le_rfl
  rw [mul_assoc R]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  change 40*π*Real.sqrt (fraction c i j)+‖a‖*T ≤ _
  linarith only [show 0 ≤ T*Real.sqrt (fraction c i j) by positivity,
    show 0 ≤ π*‖a‖ by positivity]

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
