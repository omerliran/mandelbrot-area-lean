module

public import MandelbrotArea.RimReturnPlaneStillInner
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Flat motion of weak visits up to any compact fraction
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Still
open Revisit Pivot

/-- Uniform on every fixed fraction of the allowed disk. The weight
constraint uses only the prefix through i. The response test combines
the derivative at i with every earlier complex sum. -/
public theorem motion (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧ ∀ {k i : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      (∀ j ≤ i, ‖dyn c (i+1)‖*‖partialSum c (j+1)‖*R ≤ η*‖critical k c‖^2) →
      ∀ a ∈ closedBall c (α*R), ‖critical i a-critical i c‖ ≤ ε*‖critical k c‖ := by
  obtain ⟨β,l,w⟩ := exists_between v
  have P := p.trans l
  obtain ⟨M,d,m,r,G⟩ := outer s f b t u P w
  obtain ⟨δ,q,_,H⟩ := inner b u
  obtain ⟨τ,j,A⟩ := interpolate (div_pos p P) ((div_lt_one P).mpr l) q m e
  obtain ⟨η,o,C⟩ := H j
  refine ⟨η,d,o,r,?_⟩
  intro k i R U Y I Q y D F V a Z
  have J := mul_le_of_le_one_left y.le w.le
  refine A (c:=c) (a:=a) (r:=‖critical k c‖) (F:=fun z ↦ critical i z-critical i c) (mul_pos P y) (norm_nonneg _)
    ((critical_entire i).sub_const _) ?_ ?_ ?_
  · intro z h
    exact G U Y I Q ((mem_closedBall.mp h).trans (mul_le_mul_of_nonneg_left D P.le))
      ((mul_le_mul_of_nonneg_left ((mem_closedBall.mp h).trans J) (weights_pos c i).le).trans F)
  · intro z h
    exact C s U I F V ((mem_closedBall.mp h).trans (mul_le_mul_of_nonneg_left J q.le))
  · rw [← mul_assoc,div_mul_cancel₀ _ P.ne']
    exact mem_closedBall.mp Z

/-- In particular a weak phase derivative suffices. No collision,
assumption on the phases of earlier terms, or lower bound on the
distance R to the nearest center is needed. -/
public theorem weak (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) :
    ∃ θ d : ℝ, 0 < θ ∧ 0 < d ∧ ∀ {k i : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → i ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖dyn c (i+1)‖ ≤ θ →
      0 < R → R ≤ proximity c k → weights c i*R ≤ L*‖critical k c‖^2 →
      ∀ a ∈ closedBall c (α*R), ‖critical i a-critical i c‖ ≤ ε*‖critical k c‖ := by
  obtain ⟨η,d,q,l,F⟩ := motion s f b t u p v e
  have j := one_pos.trans_le u
  refine ⟨η/L,d,div_pos q j,l,?_⟩
  intro k i R U Y I Q V y D W
  apply F U Y I Q y D W
  intro h J
  rw [mul_assoc]
  apply (mul_le_mul V ((mul_le_mul_of_nonneg_right
    (partialSum_le (Nat.succ_le_succ J)) y.le).trans W) (by positivity)
    (div_pos q j).le).trans_eq
  rw [← mul_assoc,div_mul_cancel₀ _ j.ne']
end Still
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
