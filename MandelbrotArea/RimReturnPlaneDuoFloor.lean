module

public import MandelbrotArea.RimReturnPlaneFlightPassage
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
# Full local counts from isolation at the first visit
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

/-- A visit separated only from its predecessors controls all nearby visits
through k, even when the first visit lies in the last half of the orbit. -/
public theorem first_floor (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < σ) :
    ∃ R η : ℝ, ∃ J : ℕ, 0 < R ∧ R ≤ 1 ∧ 0 < η ∧
    ∀ {c : ℂ} {k i : ℕ}, InfiniteReturns c → Shielded c k B → i ≤ k →
      ‖Moment.point c k i‖ ≤ T →
      (∀ n < i, σ ≤ dist (Moment.point c k n) (Moment.point c k i)) →
      (visits c k k (Moment.point c k i) R).card ≤ J ∧
      ∀ n ∈ visits c k k (Moment.point c k i) R, η ≤ ‖dyn c (n+1)‖ := by
  have v : 1 ≤ T+1 := by linarith
  have u := half_pos p
  obtain ⟨δ,q,H⟩ := Exchange.packet b t u
  obtain ⟨d,e,N,a,g,F⟩ := local_count b t q 1
  obtain ⟨α,m,G⟩ := Sweep.Packet.shielded 2 b v (half_pos u)
  let R := min 1 (min d (σ/4))
  have r : 0 < R := by unfold R; positivity
  have y : R ≤ 1 := min_le_left _ _
  have o : R ≤ σ/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨J,K⟩ := Sweep.count b v (lt_min g m)
  refine ⟨R,min e α,J,r,y,lt_min g m,?_⟩
  intro c k i s h l z j
  have L := norm_pos_iff.mpr (s.no_center k)
  let I := visits c k k (Moment.point c k i) R
  have size (n : ℕ) (w : n ∈ I) : ‖critical n c‖ ≤ (T+1)*‖critical k c‖ := by
    have Y := post_size w z y
    rwa [Moment.point,norm_div,div_le_iff₀ L] at Y
  have floor (n : ℕ) (w : n ∈ I) : min e α ≤ ‖dyn c (n+1)‖ := by
    by_cases A : 2*(i+1) ≤ k+1
    · have D : δ ≤ ‖dyn c (i+1)‖ := by
        by_contra! Z
        obtain ⟨n₀,f,_,C⟩ := H s h l z Z.le
        exact (half_lt_self p).not_ge ((j _ f).trans C)
      have Y := F s h (le_refl k) (FlightInterior.Interior.of_mul (by simpa using A)) D z
      exact (min_le_left _ _).trans (Y.2 n (mem_visits.mpr
        ⟨(mem_visits.mp w).1,(mem_visits.mp w).2.trans
          ((min_le_right _ _).trans (min_le_left _ _))⟩)).le
    apply (min_le_right _ _).trans
    by_contra! f
    obtain ⟨n₀,_,M,_,P,_⟩ := G s h (mem_visits.mp w).1 f.le (size n w)
    have E : n₀ < i := by have := (mem_visits.mp w).1; omega
    have X : dist (Moment.point c k n₀) (Moment.point c k n) ≤ σ/2/2 := by
      rwa [Moment.point,Moment.point,dist_eq_norm,← sub_div,norm_div,div_le_iff₀ L,
        ← dist_eq_norm]
    linarith only [j _ E,X,(mem_visits.mp w).2,o,p,
      dist_triangle (Moment.point c k n₀) (Moment.point c k n) (Moment.point c k i)]
  exact ⟨K s h (fun n w ↦ ⟨(mem_visits.mp w).1,size n w,floor n w⟩),floor⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
