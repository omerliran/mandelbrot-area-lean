module

public import MandelbrotArea.RimReturnPlaneDuoPoles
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
# Cancellation of the parameter term for two pairs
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

variable {S₀ : ℝ → ℕ → Prop}

@[expose] public def changeAt (c : ℂ) (i j : ℕ) := velocity c i - velocity c j

@[expose] public def difference (c : ℂ) (k i j : ℕ) (z : ℂ) :=
  Moment.part c k i z - Moment.part c k j z

public lemma change_cost (s : InfiniteReturns c) (l : i ≤ k) (w : j ≤ k)
    (g : fraction c i j ≤ 1/2) :
    Budget c (changeAt c i j) (fun z ↦ Ratio.field c i z - Ratio.field c j z)
      (40*π*Real.sqrt (fraction c i j)) := by
  have p := norm_pos_iff.mpr (s.no_center i)
  obtain ⟨β,H⟩ := QuadTransfer.construct (s.nonzero (k+1))
  have h : ‖critical i c-critical j c‖ ≤ ‖critical i c‖/2 := by
    linarith only [(div_le_iff₀ p).mp g]
  exact (FlightDelta.budget H l w h).increase
    (FlightDelta.root (by positivity) (g.trans (by norm_num)))

public lemma zero_cost (s : InfiniteReturns c) (i₀ : i ≤ k) (j₀ : j ≤ k)
    (n₀ : n ≤ k) (m₀ : m ≤ k) (f : fraction c i j ≤ 1/2)
    (g : fraction c n m ≤ 1/2) (v : changeAt c i j = a*changeAt c n m) :
    ∃ F, Budget c 0 F (40*π*Real.sqrt (fraction c i j)+
      ‖a‖*(40*π*Real.sqrt (fraction c n m))) ∧
      ∀ z, zoom (critical k c) F z = difference c k i j z - a*difference c k n m z := by
  have A := (change_cost s i₀ j₀ f).subtract (change_cost s n₀ m₀ g) a
  rw [v,sub_self] at A
  refine ⟨_,A,?_⟩
  intro z
  unfold changeAt at v
  simp only [difference,Moment.part,Moment.corrected,zoom,div_eq_mul_inv]
  linear_combination -(critical k c*z⁻¹)*v

public lemma uniform_cost (s : InfiniteReturns c) (v : ¬Ample c)
    (b : 1 ≤ B) (p : 1 ≤ M) (q : Access c M S₀) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {k i j n m : ℕ} {a z : ℂ}, ‖critical k c‖ < r →
      Shielded c k B → S₀ r k → i ≤ k → j ≤ k → n ≤ k → m ≤ k →
      fraction c i j ≤ 1/2 → fraction c n m ≤ 1/2 →
      changeAt c i j = a*changeAt c n m → TestedOn c k M z →
      ‖difference c k i j z - a*difference c k n m z‖ ≤
        C*(Real.sqrt (fraction c i j)+‖a‖*Real.sqrt (fraction c n m)) := by
  obtain ⟨r,R,l,w,H⟩ := estimate_eq_via s v b p q
  obtain ⟨A,y,W⟩ := FlightWindow.source b
  have L := p.trans w
  have t := one_pos.trans_le L
  refine ⟨r,R*(40*π),l,by positivity,?_⟩
  intro k i j n m a z u h e i₀ j₀ n₀ m₀ f g E X
  have Ω := W s h (norm_nonneg _)
  obtain ⟨F,d,Y⟩ := zero_cost s i₀ j₀ n₀ m₀ f g E
  have Z : 0 ≤ 40*π*Real.sqrt (fraction c i j)+
      ‖a‖*(40*π*Real.sqrt (fraction c n m)) := by positivity
  have J : AnalyticOnNhd ℂ (fun z ↦ difference c k i j z-a*difference c k n m z)
      (patch c k R) := by
    intro x m
    exact (((Moment.simple Ω i₀ 0).sub (Moment.simple Ω j₀ 0)).sub
      (((Moment.simple Ω n₀ 0).sub (Moment.simple Ω m₀ 0)).scalar a)).analytic _ L _
        (Moment.window_iff.mp m)
  exact (H u h e d Z J (fun z _ ↦ Y z) X).trans_eq (by ring)

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
