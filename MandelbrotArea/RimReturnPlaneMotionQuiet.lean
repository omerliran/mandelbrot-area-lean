module

public import MandelbrotArea.RimReturnPlaneMotionShort
public import MandelbrotArea.RimReturnPlaneFlightInterior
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
# An annulus with no visits for lags of positive relative size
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- A finite local visit bound gives a gap of any prescribed
relative width about the marked position. No convergence of the
marked position itself is needed. -/
public lemma prefix_ring (L : Ultrafilter ι) (Q : ι → ℂ)
    (p : 0 < R) (m : 1 ≤ M)
    (h : ∃ N : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ᶠ v in (L:Filter ι),
      (Moment.visits c (κ₀ v) (κ₀ v) (Q v) d).card ≤ N) :
    ∃ r : ℝ, 0 < r ∧ (M+2)*r ≤ R ∧ ∀ᶠ v in (L:Filter ι), ∀ n ≤ κ₀ v,
      dist (Moment.point c (κ₀ v) n) (Q v) ≤ r/2 ∨
        (M+2)*r < dist (Moment.point c (κ₀ v) n) (Q v) := by
  let J := fun (v : ι) (d : ℝ) ↦ Moment.visits c (κ₀ v) (κ₀ v) (Q v) d
  let N := Nat.find h
  obtain ⟨d,a,H⟩ := Nat.find_spec h
  have B := one_pos.trans_le m
  let r := min R d / (M+2)
  have P : 0 < r := div_pos (lt_min p a) (by positivity)
  have D : (M+2)*r = min R d := mul_div_cancel₀ _ (by positivity)
  have A : (M+2)*r ≤ d := D.trans_le (min_le_right ..)
  have G : ∀ᶠ v in (L:Filter ι), N ≤ (J v (r/2)).card := by
    by_contra e
    have U := Ultrafilter.eventually_not.mpr e
    obtain ⟨v,u⟩ := U.exists
    have E : N-1 < N := by omega
    apply Nat.find_min h E
    exact ⟨r/2,half_pos P,U.mono fun i x ↦ (Nat.le_sub_one_of_lt (not_le.mp x))⟩
  refine ⟨r,P,D.trans_le (min_le_left ..),?_⟩
  filter_upwards [G,H] with v y z n w
  by_cases l : dist (Moment.point c (κ₀ v) n) (Q v) ≤ r/2
  · exact Or.inl l
  right
  by_contra! t
  have S : J v (r/2) ⊂ J v d := by
    constructor
    · intro i j
      obtain ⟨k,b⟩ := mem_visits.mp j
      exact mem_visits.mpr ⟨k,b.trans (by linarith only [A,P,mul_pos B P])⟩
    intro u
    exact l (mem_visits.mp (u (mem_visits.mpr ⟨w,t.trans A⟩))).2
  exact (Finset.card_lt_card S).not_ge (z.trans y)

public theorem interior_ring (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (z : ∀ᶠ v in (L:Filter ι), κ₀ v < m*(J₁ v-I₀ v)) (p : 0 < R) (a : 1 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ (M+2)*r ≤ R ∧ ∀ᶠ v in (L:Filter ι), ∀ n ≤ κ₀ v,
      dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)) ≤ r/2 ∨
        (M+2)*r < dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) (I₀ v)) := by
  obtain ⟨d,_,N,d₀,_,H⟩ := local_count b₀ t e m
  apply prefix_ring L (fun v ↦ Moment.point c (κ₀ v) (I₀ v)) p a
  refine ⟨N,d,d₀,?_⟩
  filter_upwards [w _ one_pos,z] with v g h
  have E := g.2.first
  have D := g.2.last
  have X := Nat.mul_le_mul_left m (show J₁ v-I₀ v+(I₀ v+1) ≤ κ₀ v+1 by omega)
  rw [Nat.mul_add] at X
  have U : FlightInterior.Interior (κ₀ v) (I₀ v+1) m :=
    FlightInterior.Interior.of_mul (by rw [Nat.succ_mul]; omega)
  exact (H s g.1 le_rfl U g.2.strong g.2.bounded).1

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
