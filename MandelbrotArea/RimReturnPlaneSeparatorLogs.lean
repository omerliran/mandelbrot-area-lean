module

public import MandelbrotArea.RimReturnPlaneSeparatorTraces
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
# Coherence of logarithms for disjoint moving coordinates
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

/-- Coherent choices of logarithms for the ratios of all the
obstacle coordinates on the original parameter fiber. -/
public theorem logs (p : 0 < β) (q : β < 1) (u : 1 ≤ A) :
    ∃ M d : ℝ, 0 < d ∧ ∀ {c a : ℂ} {R : ℝ} {g : ℂ → ℂ} {𝒱},
      Traces c a R A g 𝒱 → a ∈ closedBall c (β*R) →
        ∃ S, Coherent S M d ∧ ∀ V ∈ 𝒱, ∃ x ∈ S, exp x = 1+g c*V c := by
  have P := one_pos.trans_le u
  let H := 2/(1-β)
  obtain ⟨M,m,J⟩ := bounded_log H (show 0 < 2+A*A by positivity)
  obtain ⟨d,o,W⟩ := traces_close p.le q u (show 0 < Real.exp (-M)/4 by positivity)
  refine ⟨M,d,o,?_⟩
  intro c a R g 𝒱 T l
  let D := closedBall c (β*R)
  let S := {x | ∃ V ∈ 𝒱, ∃ F : ℂ → ℂ, F a = 0 ∧ ContinuousOn F D ∧
    (∀ z ∈ D, exp (F z) = 1+g z*V z ∧ ‖F z‖ ≤ M) ∧ F c = x}
  have Q : c ∈ D := mem_closedBall_self (mul_pos p T.pos).le
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · exact ⟨_,T.zero,fun _ ↦ 0,rfl,continuousOn_const,
      fun _ _ ↦ by simp [m.le],rfl⟩
  · rintro _ ⟨V,_,F,_,_,B,rfl⟩
    exact (B _ Q).2
  · rintro _ ⟨V,j,F,r,b,B,rfl⟩ _ ⟨Y,k,G,t,w,E,rfl⟩ i
    rw [(B c Q).1,(E c Q).1] at i
    apply le_trans _ (by norm_num : (1:ℝ)/2 ≤ 1)
    refine (Rescaling.Growth.lift_close (convex_closedBall _ _).isPreconnected
      l Q b w (r.trans t.symm) (fun z h ↦ (E z h).2) ?_).le
    intro z h
    rw [(B z h).1,(E z h).1]
    exact W T V j Y k i z h
  intro V j
  have X := sub_pos.mpr q
  have Y := T.pos
  have C : Punctures.Core c R (β*R) ((1-β)*R) H := by
    refine ⟨mul_pos X Y,by linarith,?_⟩
    have E : (1-β)*R*H = 2*R := by unfold H; field_simp
    rw [E]
    linarith only [mul_lt_of_lt_one_left Y q]
  have B : ∀ z ∈ ball c R, ‖1+g z*V z‖ < 2+A*A := by
    intro z h
    apply (norm_add_le _ _).trans_lt
    rw [norm_one,norm_mul]
    linarith only [mul_le_mul (T.upper z h) (T.bound V j z h) (norm_nonneg _) P.le]
  obtain ⟨F,f,b,Z⟩ := J (f:=fun z ↦ 1+g z*V z) C
    (analyticOnNhd_const.add (T.hol.mul (T.ana V j))) (T.avoids V j) B l
    (by simp only [T.meet,zero_mul,add_zero])
  exact ⟨F c,⟨V,j,F,f,b,Z,rfl⟩,(Z c Q).1⟩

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
