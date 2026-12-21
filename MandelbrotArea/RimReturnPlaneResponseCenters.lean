module

public import MandelbrotArea.RimReturnPlaneResponseMean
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
# Center exclusion on the full weighted scale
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
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

/-- The whole orbit prefix stays in arbitrarily small relative
disks. The tested parameter disk uses just that prefix's weight. -/
public theorem relative (s : InfiniteReturns c) (h : Mean c)
    (b : 1 ≤ B) (u : 1 ≤ L) (e : 0 < ε) :
    ∃ d > (0:ℝ), ∀ {k n : ℕ} {a : ℂ}, Shielded c k B → ‖critical k c‖ < d →
      n ≤ k → weights c n*dist a c ≤ L*‖critical k c‖^2 →
      ∀ i ≤ n, ‖critical i a-critical i c‖ ≤ ε*‖critical i c‖ := by
  obtain ⟨η,p,H⟩ := approximation s b u e
  obtain ⟨M,m,G⟩ := h η p
  obtain ⟨d,q,F⟩ := H M m
  refine ⟨d,q,?_⟩
  intro k n a U D I P
  obtain ⟨Y,K,Q⟩ := G n
  exact F U D I K Q a P

/-- A center inside the tested disk forces large mean defect
for every bounded proposed response. -/
public theorem obstruction (s : InfiniteReturns c) (b : 1 ≤ B) (u : 1 ≤ L) :
    ∃ η > (0:ℝ), ∀ M : ℝ, 1 ≤ M → ∃ d > (0:ℝ),
      ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d → n ≤ k →
      weights c n*proximity c n ≤ L*‖critical k c‖^2 →
      ∀ Y : ℕ → ℂ, (∀ i ≤ n, ‖Y i‖ ≤ M) → η*weights c n < defect c Y n := by
  obtain ⟨η,p,H⟩ := approximation s b u (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨η,p,?_⟩
  intro M m
  obtain ⟨d,q,F⟩ := H M m
  refine ⟨d,q,?_⟩
  intro k n U D I P Y K
  by_contra! Q
  let V := closest c n
  have J : period V-1 ≤ n := Nat.sub_le_iff_le_add.mpr (closest_spec c n).1
  unfold proximity at P
  rw [dist_comm] at P
  have T := F U D I K Q _ P _ J
  rw [(central_hit V).hit,zero_sub,norm_neg] at T
  linarith only [T,norm_pos_iff.mpr (s.no_center (period V-1))]

/-- No hypothesis on the earlier visits, their derivatives, the
distances between visits, or the existence of coverage is used. -/
public theorem far (s : InfiniteReturns c) (h : Mean c) (b : 1 ≤ B) (L : ℝ) :
    ∃ d > (0:ℝ), ∀ {k n : ℕ}, Shielded c k B → ‖critical k c‖ < d →
      n ≤ k → L*‖critical k c‖^2 < weights c n*proximity c n := by
  obtain ⟨η,p,H⟩ := obstruction s b (show 1 ≤ max 1 L from le_max_left ..)
  obtain ⟨M,m,G⟩ := h η p
  obtain ⟨d,q,F⟩ := H M m
  refine ⟨d,q,?_⟩
  intro k n U D I
  by_contra! Q
  obtain ⟨Y,K,J⟩ := G n
  exact J.not_gt (F U D I
    (Q.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))) Y K)
end Response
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
