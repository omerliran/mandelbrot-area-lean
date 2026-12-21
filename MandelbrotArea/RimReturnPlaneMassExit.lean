module

public import MandelbrotArea.RimReturnPlaneMassWindows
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

/-!
# Derivative expansion at the exits of two nearby visits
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

public lemma physical (s : InfiniteReturns c) (V : Revisit c k i j T η δ) :
    ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖critical j c‖ ≤ T*‖critical k c‖ ∧
      dist (critical j c) (critical i c) ≤ δ*‖critical k c‖ := by
  have Q := norm_pos_iff.mpr (s.no_center k)
  have G := V.gap
  rw [Moment.point,Moment.point,dist_eq_norm,← sub_div,norm_div,div_le_iff₀ Q,
    ← dist_eq_norm] at G
  have L := V.bounded
  have R := V.next
  rw [Moment.point,norm_div,div_le_iff₀ Q] at L R
  exact ⟨L,R,G⟩

/-- Loss of at most half of the excess over one when shifting the
phase derivative ratio by one time step. -/
public theorem exit_growth (b : 1 ≤ B) (p : 0 < α) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {T η : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η d →
      (1+α)*‖dyn c i‖ ≤ ‖dyn c j‖ →
        (1+α/2)*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨K,t,H⟩ := FlightWindow.source b
  have q := one_pos.trans_le t
  let d := α/(2*(1+α)*K)
  have o : 0 < d := by unfold d; positivity
  refine ⟨d,o,?_⟩
  intro c k i j T η s U V W
  have L := (H s U (norm_nonneg _)).earlier i (V.first.le.trans V.last)
  have E := (physical s V).2.2.trans (mul_le_mul_of_nonneg_left L o.le)
  have G := norm_sub_norm_le (critical i c) (critical j c)
  rw [norm_sub_rev,← dist_eq_norm] at G
  have D : (1+α/2)*‖critical i c‖ ≤ (1+α)*‖critical j c‖ := by
    have X := mul_le_mul_of_nonneg_left (G.trans E) (show 0 ≤ 2*(1+α) by positivity)
    have Y : 2*(1+α)*(d*(K*‖critical i c‖)) = α*‖critical i c‖ := by
      unfold d
      field_simp
    linarith only [X,Y]
  rw [critical_step,critical_step]
  linarith only [mul_le_mul_of_nonneg_right D (norm_nonneg (dyn c i)),
    mul_le_mul_of_nonneg_left W (norm_nonneg (critical j c))]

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
