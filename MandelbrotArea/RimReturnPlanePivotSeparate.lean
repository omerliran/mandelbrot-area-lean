module

public import MandelbrotArea.RimReturnPlanePivotTail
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
# Isolation of all earlier strong visits from every other position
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
namespace Pivot
open Revisit

/-- Every earlier strong visit, and every strong visit with a
positive fraction of mass still to come, is separated from ALL
the other positions. The other visit need not be strong. -/
public theorem separate (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε)
    (m : 1 ≤ M) (q : 0 < θ) (y : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k l : ℕ}, Shielded c k B →
      l ≤ k → ‖critical l c‖ ≤ M*‖critical k c‖ → θ ≤ ‖dyn c (l+1)‖ →
      ε*weights c k ≤ ‖partialSum c (l+1)‖ →
      ∀ i ≤ k, ‖critical i c‖ ≤ T*‖critical k c‖ → η ≤ ‖dyn c (i+1)‖ →
      (i ≤ l ∨ α*weights c k ≤ weights c k-weights c i) →
      ∀ j ≤ k, j ≠ i → δ*‖critical k c‖ < dist (critical j c) (critical i c) := by
  obtain ⟨R,h,_,u,v,F⟩ := peak_window s f b t p e
  obtain ⟨S₀,g,_,a,d,G⟩ := mass_window b t p y
  obtain ⟨w,z,H⟩ := terminal_pairs s f b (show 1 ≤ T+1 by linarith only [t])
    (lt_min p (lt_min v d)) e m q y
  let δ := min (min R S₀) (min 1 w)
  refine ⟨δ,lt_min (lt_min u a) (lt_min one_pos z),?_⟩
  intro k l U L X Y W i I A B₁ Z j J N
  by_contra! D
  have P := norm_pos_iff.mpr (s.no_center k)
  have V : ‖Moment.point c k i‖ ≤ T := by rwa [Moment.point,norm_div,div_le_iff₀ P]
  have C : dist (Moment.point c k j) (Moment.point c k i) ≤ δ := by
    rwa [Moment.point,Moment.point,scale_dist,div_le_iff₀ P]
  have E : ‖Moment.point c k j‖ ≤ T+1 := by
    have R₁ := norm_sub_norm_le (Moment.point c k j) (Moment.point c k i)
    rw [dist_eq_norm] at C
    linarith only [C,V,R₁,show δ ≤ 1 from (min_le_right ..).trans (min_le_left ..)]
  have K : min η (min h g) ≤ ‖dyn c (j+1)‖ := by
    apply (min_le_right ..).trans
    rcases Z with Q|Q
    · exact (min_le_left ..).trans
        ((F U I B₁ V ⟨l,Q,L,W⟩).2 _ (mem_visits.mpr
          ⟨J,C.trans ((min_le_left ..).trans (min_le_left ..))⟩))
    exact (min_le_right ..).trans
      ((G s U I B₁ V Q).2 _ (mem_visits.mpr
        ⟨J,C.trans ((min_le_left ..).trans (min_le_right ..))⟩))
  have A₁ : ‖Moment.point c k i‖ ≤ T+1 := by linarith only [V]
  have D₁ : dist (Moment.point c k j) (Moment.point c k i) ≤ w :=
    C.trans ((min_le_right ..).trans (min_le_right ..))
  rcases lt_or_gt_of_ne N with O|O
  · rw [dist_comm] at D₁
    obtain ⟨Q,R₂,_⟩ := H U ⟨O,I,K,E,A₁,D₁⟩ L X Y W
    rcases Z with Z|Z
    · omega
    linarith only [R₂,Z,weights_mono c O.le]
  obtain ⟨Q,R₂,_⟩ := H U ⟨O,J,(min_le_left ..).trans B₁,A₁,E,D₁⟩ L X Y W
  exact Z.elim Q.not_ge R₂.not_ge
end Pivot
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
