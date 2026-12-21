module

public import MandelbrotArea.RimReturnPlaneTurningWitness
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
# Coverage from a moving pair without two witnesses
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
namespace Turning
open Revisit Pivot Still

/-- Both ends of a close pair have witnesses, even if motion was
observed only at the later end. In particular their two stationary
parameters must be distinct by uniqueness. -/
public theorem paired (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (o : 0 < δ) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∀ {k i j : ℕ} {R : ℝ},
      Shielded c k B → ‖critical k c‖ < d → i < j → j ≤ k →
      ‖critical j c‖ ≤ T*‖critical k c‖ →
      0 < R → R ≤ proximity c k → weights c j*R ≤ L*‖critical k c‖^2 →
      Still.moves c k j α R ε →
      dist (critical i c) (critical j c) ≤ ρ*‖critical k c‖ →
      witness c i (δ*R) ∧ witness c j (δ*R) := by
  have t₁ : 1 ≤ T+1 := by linarith only [t]
  obtain ⟨ρ,d,l,m,H⟩ := all_visits s f b t₁ u p v (half_pos e) o
  obtain ⟨γ,k,j₀,_,q,F⟩ := Still.neighbors s f b t u p v e
  refine ⟨min ρ γ,min d k,lt_min l j₀,lt_min m q,?_⟩
  rintro k i j R U Y I J Q y D W ⟨a,A,E⟩ C
  obtain ⟨Y₁,Y₂⟩ := lt_min_iff.mp Y
  have r := norm_nonneg (critical k c)
  obtain ⟨Q₀,E₀⟩ := F U Y₂ J (I.le.trans J) Q y D W A E
    (C.trans (mul_le_mul_of_nonneg_right (min_le_right ..) r))
  have Q₁ := Q.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) r)
  have M : Still.moves c k j α R (ε/2) :=
    ⟨a,A,(mul_le_mul_of_nonneg_right (half_le_self e.le) r).trans_lt E⟩
  have S := @H k i j R U Y₁ I J Q₁ y D W M
    (C.trans (mul_le_mul_of_nonneg_right (min_le_left ..) r))
  exact ⟨S (I.le.trans J) Q₀ y D
    ((mul_le_mul_of_nonneg_right (weights_mono c I.le) y.le).trans W) ⟨a,A,E₀⟩,
    S J Q₁ y D W M⟩

/-- Coverage follows when either endpoint lacks either kind of
witness along arbitrarily close moving pairs at a fixed scale ratio.
For instance, local injectivity on that fraction suffices. -/
public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (p : 0 < α) (v : α < 1) (e : 0 < ε) (o : 0 < δ)
    (h : ∀ ρ d : ℝ, 0 < ρ → 0 < d → ∃ k i j : ℕ, ∃ R : ℝ,
      Shielded c k B ∧ ‖critical k c‖ < d ∧ i < j ∧ j ≤ k ∧
      ‖critical j c‖ ≤ T*‖critical k c‖ ∧
      0 < R ∧ R ≤ proximity c k ∧ weights c j*R ≤ L*‖critical k c‖^2 ∧
      Still.moves c k j α R ε ∧
      dist (critical i c) (critical j c) ≤ ρ*‖critical k c‖ ∧
      ¬(witness c i (δ*R) ∧ witness c j (δ*R))) :
    Ample c := by
  by_contra f
  obtain ⟨ρ,d,l,m,H⟩ := paired s f b t u p v e o
  obtain ⟨_,_,_,_,U,Y,I,J,Q,y,D,W,A,C,N⟩ := h ρ d l m
  exact N (H U Y I J Q y D W A C)
end Turning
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
