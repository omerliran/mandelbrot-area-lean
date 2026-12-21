module

public import MandelbrotArea.RimReturnPlaneOscillationExcursion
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
# Simultaneous variation on two disjoint intervals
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
namespace Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}

/-- Change of a reciprocal derivative at an arbitrary orbit time. -/
@[expose] public def jump (c a : ℂ) (n : ℕ) : ℂ :=
  (dyn a n)⁻¹-(dyn c n)⁻¹

public lemma jump_sum (a c : ℂ) (i : ℕ) :
    ∑ n ∈ Finset.range (i+1), jump c a n =
      partialSum a (i+1)-partialSum c (i+1) := by
  simp only [jump,partialSum,Finset.sum_sub_distrib]

/-- One parameter produces large signed changes on two disjoint
blocks. The lower bound uses the weight of the entire history. -/
public theorem blocks (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (l : 0 < ρ) :
    ∃ η d : ℝ, 0 < η ∧ 0 < d ∧
      ∀ {k i j : ℕ} {R : ℝ}, Moving c k i j B T L α ε R d →
        ∃ a ∈ closedBall c (ρ*R),
          η*weights c k < ‖∑ n ∈ Finset.range (i+1), jump c a n‖ ∧
          η*weights c k < ‖∑ n ∈ Finset.Ico (i+1) (j+1), jump c a n‖ ∧
          ∀ n ≤ k, dyn a n ≠ 0 ∧ ‖jump c a n‖ ≤ ‖dyn c n‖⁻¹ := by
  obtain ⟨γ,K,d,g,_,m,y,H⟩ := excursion s f b t u p v e l
  obtain ⟨_,μ,_,d₀,_,_,q,_,r,_,F⟩ := limits s f b t u p v e
  let τ := γ*K/4
  have o : 0 < τ := by unfold τ;positivity
  obtain ⟨d₁,h,G⟩ := quiet s f b t u p v e o
  have w := one_pos.trans_le u
  let η := τ*μ/L
  have z : 0 < η := by unfold η;positivity
  refine ⟨η,min d (min d₀ d₁),z,lt_min y (lt_min r h),?_⟩
  intro k i j R P
  obtain ⟨a,A,X,Y,J⟩ := H (relax P (min_le_left ..))
  have D := relax P (min_le_right ..)
  obtain ⟨U,V⟩ := G (relax D (min_le_right ..))
  have W := (F (relax D (min_le_left ..))).2.2.2
  have B₀ : R*(η*weights c k) ≤ τ*‖critical k c‖^2 := by
    apply le_of_mul_le_mul_left _ w
    have H₀ := (mul_le_mul_of_nonneg_right W P.pos.le).trans P.cost
    have C : η*L = τ*μ := div_mul_cancel₀ _ w.ne'
    linarith only [mul_le_mul_of_nonneg_left H₀ o.le,
      congrArg (· * (weights c k*R)) C]
  let x := partialSum a (i+1)-partialSum c (i+1)
  let z₀ := partialSum a (j+1)-partialSum c (j+1)
  have O : R*‖z₀‖+2*(τ*‖critical k c‖^2) < R*‖x‖ := by
    unfold x z₀
    have C : 4*τ = γ*K := by unfold τ;ring
    linarith only [mul_lt_mul_of_pos_left X g,mul_le_mul_of_nonneg_left Y P.pos.le,U,V,
      mul_le_mul_of_nonneg_left (norm_sub_norm_le (partialSum a (i+1))
        (partialSum c (i+1))) P.pos.le,
      mul_le_mul_of_nonneg_left (norm_sub_le (partialSum a (j+1))
        (partialSum c (j+1))) P.pos.le,congrArg (· * ‖critical k c‖^2) C]
  refine ⟨a,A,?_,?_,J⟩
  · rw [jump_sum]
    change _ < ‖x‖
    apply lt_of_mul_lt_mul_left _ P.pos.le
    linarith only [O,B₀,mul_nonneg P.pos.le (norm_nonneg z₀),
      mul_nonneg o.le (sq_nonneg ‖critical k c‖)]
  rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ P.first.le),jump_sum,jump_sum]
  change _ < ‖z₀-x‖
  rw [norm_sub_rev]
  apply lt_of_mul_lt_mul_left _ P.pos.le
  linarith only [O,B₀,mul_nonneg o.le (sq_nonneg ‖critical k c‖),
    mul_le_mul_of_nonneg_left (norm_sub_norm_le x z₀) P.pos.le]
end Oscillation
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
