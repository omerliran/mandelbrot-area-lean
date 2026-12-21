module

public import MandelbrotArea.RimReturnPlaneSuffixGap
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
# Wide phase disks through an entire final segment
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

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}

public lemma injective (p : 0 < R) (l : i ≤ k)
    (H : Backward.Inverse c (critical k c) (critical i c) (k-i) R)
    (v : 4*L*‖dyn c k‖ ≤ R) (s : InfiniteReturns c) :
    InjOn ((quad c)^[k-i]) (ball (critical i c) (L*‖dyn c i‖)) := by
  obtain ⟨g,F,G⟩ := H
  have Z := F.slope (mem_ball_self (x:=(0:ℂ)) one_pos)
  rw [G] at Z
  have D : L*‖dyn c i‖ ≤ ‖deriv g 0‖/4 := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (s.nonzero k))
    rw [Visits.chain_rule l,norm_mul] at v ⊢
    linarith only [mul_le_mul_of_nonneg_right v (norm_nonneg (dyn c i)),
      congrArg (fun t : ℝ ↦ t*‖dyn c i‖) Z]
  have K := koebe_quarter F.ana F.inj
  rw [G] at K
  rintro _ hx _ hy e
  obtain ⟨x,X,rfl⟩ := K (ball_subset_ball D hx)
  obtain ⟨y,Y,rfl⟩ := K (ball_subset_ball D hy)
  rw [F.solves x X,F.solves y Y] at e
  exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel e))

/-- Phase disks in the natural derivative units, simultaneously for
every interval inside the quiet segment. -/
@[expose] public def Wide (c : ℂ) (k j : ℕ) (L : ℝ) : Prop :=
  ∀ i n, j ≤ i → i ≤ n → n ≤ k →
    InjOn ((quad c)^[n-i]) (ball (critical i c) (L*‖dyn c i‖))

public theorem wide (b : 1 ≤ B) (t : 0 < L) (p : 0 < β) :
    ∃ A η : ℝ, 1 ≤ A ∧ 0 < η ∧ ∀ {c : ℂ} {k j : ℕ},
      InfiniteReturns c → Shielded c k B → β ≤ ‖dyn c (k+1)‖ →
      Quiet c k j A η → Wide c k j (L*‖critical k c‖^2) := by
  have y := one_pos.trans_le Span.scale_one
  have a := one_pos.trans_le b
  let T := 2*L*(256*scaleCost*B^2)
  have d : 0 < T := by unfold T; positivity
  obtain ⟨A,η,g,e,H⟩ := backward b d p
  refine ⟨A,η,g,e,?_⟩
  intro c k j s U E Q i n I l u
  have q := norm_pos_iff.mpr (s.no_center k)
  have W := PhaseTube.shielded_slope s.exceptional_mem.2 b U
  rw [Rescaling.critical_step] at W
  have D := injective (mul_pos d q) (l.trans u) (H s U E Q i I (l.trans u))
    (L:=L*‖critical k c‖^2) (by
      unfold T
      linarith only [mul_le_mul_of_nonneg_left W (mul_pos t q).le]) s
  rw [show k-i = k-n+(n-i) by omega,iterate_add] at D
  exact D.of_comp
end Suffix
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
