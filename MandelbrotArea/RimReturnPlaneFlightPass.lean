module

public import MandelbrotArea.RimReturnPlaneFlightInterior
public import MandelbrotArea.RimReturnPlaneFlightCoverage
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
# Coverage tests using radial gaps in the critical orbit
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
variable {β₀ : ℕ → ℂ}

variable {Q : ℕ → Prop}

@[expose] public def Trial (c : ℂ) (B T R : ℝ) (J : ℕ) (ε : ℝ) (k : ℕ) :=
  ‖critical k c‖ < ε ∧ Shielded c k B ∧ ∃ i j : ℕ, ∃ x : ℂ, i < j ∧ j ≤ k ∧ ‖x‖ ≤ T ∧ (Moment.visits c k j x R).card ≤ J ∧
    dist (Moment.point c k i) x ≤ ε ∧ dist (Moment.point c k j) x ≤ ε ∧
    ∀ l ∈ Moment.visits c k j x R, ∀ n ∈ Moment.visits c k j x R, l < n →
      ‖velocity c l - velocity c n‖ ≤ ε*scaleRate c l n

public lemma Trial.relax {J : ℕ} (u : ε ≤ δ) (v : Trial c B T R J ε k) :
    Trial c B T R J δ k := by
  obtain ⟨a,b,i,j,x,o,h,l,m,f,g,G⟩ := v
  refine ⟨a.trans_le u,b,i,j,x,o,h,l,m,f.trans u,g.trans u,?_⟩
  intro l y n z t
  exact (G l y n z t).trans (mul_le_mul_of_nonneg_right u
    ((norm_nonneg _).trans (le_max_left _ _)))

@[expose] public def VisitsSlow (c : ℂ) (B T R : ℝ) (J : ℕ) (Q : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, Q k ∧ Trial c B T R J ε k

/-- The strong visit may be any one of the visits through the second
index, including the first or second. -/
@[expose] public def InteriorTrial (c : ℂ) (B T R η : ℝ) (u : ℕ) (ε : ℝ) (k : ℕ) :=
  ‖critical k c‖ < ε ∧ Shielded c k B ∧ ∃ i j h : ℕ, i < j ∧ j ≤ k ∧ h ≤ j ∧ ‖Moment.point c k h‖ ≤ T ∧
    (u+1)*(h+1) ≤ u*(k+1) ∧ η ≤ ‖dyn c (h+1)‖ ∧
    dist (Moment.point c k i) (Moment.point c k h) ≤ ε ∧
    dist (Moment.point c k j) (Moment.point c k h) ≤ ε ∧
    ∀ l ∈ Moment.visits c k j (Moment.point c k h) R,
      ∀ n ∈ Moment.visits c k j (Moment.point c k h) R, l < n →
        ‖velocity c l - velocity c n‖ ≤ ε*scaleRate c l n

public theorem InteriorTrial.reduce (u : ℕ) (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < R) :
    ∃ d : ℝ, ∃ J : ℕ, 0 < d ∧ ∀ {ε : ℝ} {k : ℕ},
      InteriorTrial c B T R η u ε k → Trial c B T d J ε k := by
  obtain ⟨a,θ,J,y,_,H⟩ := local_count b t e u
  refine ⟨min R a,J,lt_min p y,?_⟩
  rintro ε k ⟨r,W,i,j,h,o,f,_,v,I,D,F,G,Y⟩
  have L := (H s W f (FlightInterior.Interior.of_mul I) D v).1
  have sub {d} (q : min R a ≤ d) :
      Moment.visits c k j (Moment.point c k h) (min R a) ⊆
        Moment.visits c k j (Moment.point c k h) d := by
    intro l m
    exact mem_visits.mpr ⟨(mem_visits.mp m).1,(mem_visits.mp m).2.trans q⟩
  have U := sub (min_le_left _ _)
  exact ⟨r,W,i,j,_,o,f,v,(Finset.card_le_card (sub (min_le_right _ _))).trans L,
    F,G,fun l m n x ↦ Y l (U m) n (U x)⟩

@[expose] public def Inside (c : ℂ) (B T R η : ℝ) (u : ℕ) (Q : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, Q k ∧ InteriorTrial c B T R η u ε k

public theorem Inside.count {u : ℕ} (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < R) (w : Inside c B T R η u Q) :
    ∃ d : ℝ, ∃ J : ℕ, 0 < d ∧ VisitsSlow c B T d J Q := by
  obtain ⟨d,J,v,F⟩ := InteriorTrial.reduce u s b t e p
  refine ⟨d,J,v,?_⟩
  intro ε z
  obtain ⟨k,g,H⟩ := w ε z
  exact ⟨k,g,F H⟩

public theorem post_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (p : 0 < R) (w : VisitsSlow c B T R N Q)
    (U : ∀ k, Shielded c k B → Q k → Gaps c k Γ) : Ample c := by
  obtain ⟨Δ,h,F⟩ := rings s q
  apply Exchange.coverage (N:=N) s b t (le_refl 1) h p
  intro ε y
  obtain ⟨k,a,d,J,i,j,x,V⟩ := w ε y
  exact ⟨k,i,j,x,d,J,F (U _ J a),V⟩

public theorem inside_coverage {u : ℕ} (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (p : 0 < R) (w : Inside c B T R η u Q)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (U : ∀ k, Shielded c k B → Q k → Gaps c k Γ) : Ample c := by
  obtain ⟨d,J,v,H⟩ := w.count s b t e p
  exact post_coverage s b t q v H U

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
