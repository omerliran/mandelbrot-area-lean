module

public import MandelbrotArea.RimReturnPlaneTaylorFirst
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
# Relative parameter velocity somewhere in every close cluster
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
namespace Punctured
variable {D₀ E₁ E₂ : Set ℂ} {y₀ : ℂ} {N₀ : ℕ}
namespace Moment
variable {A₀ A₁ : ℝ} {β₀ : ℕ → ℂ} {β₂ : Fin (N+1) → ℂ}
open FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {g₀ g₁ : ℕ → ℂ}
private theorem descent (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K) (J : ℕ)
    (p : 0 < R) (o : R ≤ 1) :
    ∃ r ε θ : ℝ, 0 < r ∧ 0 < ε ∧ ε ≤ R ∧ 0 < θ ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      i < j → j ≤ k → ‖x‖ ≤ T → (visits c k j x R).card ≤ J →
      dist (point c k i) x ≤ ε → dist (point c k j) x ≤ ε → moves c k j x R θ := by
  induction J generalizing R with
  | zero =>
    refine ⟨1,R,1,one_pos,p,le_rfl,one_pos,?_⟩
    intro k i j x _ _ _ _ h _ _ e f _
    exact ((Finset.card_pos.mpr ⟨i,mem_visits.mpr ⟨h.le,f⟩⟩).not_ge e).elim
  | succ J ih =>
    obtain ⟨A,g,F⟩ := FlightWindow.source b
    have w := one_pos.trans_le g
    have t₀ : 1 ≤ T+1 := by linarith
    have S := lt_min (one_div_pos.mpr w) (half_pos p)
    obtain ⟨r,θ,e,y,D⟩ := speed s v b t₀ S u (floor_pos u k₀ t₀ N) N k₀
    let d := min (R/2) (θ/(2*A))
    have a : 0 < d := by unfold d; exact lt_min (half_pos p) (by positivity)
    have f : d ≤ R/2 := min_le_left _ _
    have h : d ≤ R := by linarith only [f,p]
    have q : 2*d*A ≤ θ := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp
        (show d ≤ θ/(2*A) from min_le_right _ _)]
    obtain ⟨r₁,ε,θ₁,g₁,p₁,f₁,y₁,V⟩ := ih a (h.trans o)
    refine ⟨min r r₁,ε,min θ θ₁,lt_min e g₁,p₁,f₁.trans h,lt_min y y₁,?_⟩
    intro k i j x H W t₁ E m l X C I Y
    by_cases L : (visits c k j x d).card ≤ J
    · exact (V (H.trans_le (min_le_right _ _)) W t₁ E m l X L I Y).widen h (min_le_right _ _)
    have Z : visits c k j x d = visits c k j x R := by
      apply Finset.eq_of_subset_of_card_le _ (C.trans (not_le.mp L))
      intro n z
      exact mem_visits.mpr ⟨(mem_visits.mp z).1,(mem_visits.mp z).2.trans h⟩
    have Ω := F s W t₁
    obtain ⟨l₁,U,n,M,Q,z,b₀⟩ := split Ω l m (x:=x)
      (mem_visits.mpr ⟨m.le,I.trans f₁⟩) (mem_visits.mpr ⟨le_rfl,Y.trans f₁⟩)
      (by linarith only [f]) Z
    have L₀ := (mem_visits.mp M).1.trans l
    have G := post_size M X o
    have d₀ := lower s t₁ E k₀ t₀ L₀ G
    have B₀ := D (H.trans_le (min_le_left _ _)) W t₁ E Q L₀ d₀ z
      (post_size U X o) G (b₀.trans q)
    exact ⟨l₁,U,n,M,Q,(mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      B₀.1,B₀.2⟩

/-- Uniform over all targets of norm at most T. No isolation or
separation hypothesis is needed on the initial pair. -/
public theorem cluster (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 0 < δ) (N : ℕ) (k₀ : 1 ≤ K) (p : 0 < R) :
    ∃ r ε θ : ℝ, 0 < r ∧ 0 < ε ∧ 0 < θ ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Shielded c k B →
      δ ≤ ‖dyn c (k+1)‖ → High.energy c k (N+1) ≤ K →
      i < j → j ≤ k → ‖x‖ ≤ T →
      dist (point c k i) x ≤ ε → dist (point c k j) x ≤ ε → moves c k j x R θ := by
  obtain ⟨J,C⟩ := count b t u N k₀
  obtain ⟨r,ε,θ,h,e,_,d,W⟩ := descent s v b t u N k₀ J (lt_min p one_pos) (min_le_right _ _)
  refine ⟨r,ε,θ,h,e,d,?_⟩
  intro k i j x z V g E m l w q y
  have P : visits c k j x (min R 1) ⊆ visits c k j x 1 :=
    fun _ i ↦ mem_visits.mpr ⟨(mem_visits.mp i).1,(mem_visits.mp i).2.trans (min_le_right _ _)⟩
  exact (W z V g E m l w ((Finset.card_le_card P).trans (C s V g E w l)) q y).widen
    (min_le_left _ _) le_rfl

end Moment

end Punctured

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
