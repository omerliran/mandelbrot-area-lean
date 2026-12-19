module

public import MandelbrotArea.RimReturnPlaneExchangeRates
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
# Two visits in a bounded local family force motion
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

@[expose] public def moves (c : ℂ) (k j : ℕ) (x : ℂ) (R θ : ℝ) :=
  ∃ l ∈ Moment.visits c k j x R, ∃ n ∈ Moment.visits c k j x R, l < n ∧
    θ*scaleRate c l n ≤ ‖velocity c l - velocity c n‖ ∧ velocity c l ≠ velocity c n

public lemma moves.widen (q : moves c k j x d θ) (h : d ≤ R) (p : ε ≤ θ) :
    moves c k j x R ε := by
  have v : Moment.visits c k j x d ⊆ Moment.visits c k j x R :=
    fun i m ↦ mem_visits.mpr ⟨(mem_visits.mp m).1,(mem_visits.mp m).2.trans h⟩
  obtain ⟨l,a,n,b,t,g,e⟩ := q
  have u : 0 ≤ scaleRate c l n := (norm_nonneg _).trans (le_max_left _ _)
  exact ⟨l,v a,n,v b,t,(mul_le_mul_of_nonneg_right p u).trans g,e⟩

variable {S₀ : ℝ → ℕ → Prop}

public theorem cluster_via (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (m : 1 ≤ M) (q : Access c M S₀)
    (J : ℕ) (p : 0 < R) (o : R ≤ 1) :
    ∃ r ε θ : ℝ, 0 < r ∧ 0 < ε ∧ ε ≤ R ∧ 0 < θ ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Shielded c k B →
      S₀ r k → i < j → j ≤ k → ‖x‖ ≤ T → (Moment.visits c k j x R).card ≤ J →
      dist (Moment.point c k i) x ≤ ε → dist (Moment.point c k j) x ≤ ε →
      Exchange.moves c k j x R θ := by
  induction J generalizing R with
  | zero =>
    refine ⟨1,R,1,one_pos,p,le_rfl,one_pos,?_⟩
    intro k i j x _ _ _ h _ _ e f _
    exact ((Finset.card_pos.mpr ⟨i,mem_visits.mpr ⟨h.le,f⟩⟩).not_ge e).elim
  | succ J ih =>
    obtain ⟨A,g,F⟩ := FlightWindow.source b
    have w := one_pos.trans_le g
    have t₀ : 1 ≤ T+1 := by linarith
    have S := lt_min (one_div_pos.mpr w) (half_pos p)
    obtain ⟨r,θ,e,y,D⟩ := Exchange.speed_via s v b t₀ S m q
    let d := min (R/2) (θ/2)
    have a := lt_min (half_pos p) (half_pos y)
    have f : d ≤ R/2 := min_le_left _ _
    have h : d ≤ R := by linarith only [f,p]
    obtain ⟨r₁,ε,θ₁,g₁,p₁,f₁,y₁,V⟩ := ih a (h.trans o)
    refine ⟨min r r₁,ε,min θ θ₁,lt_min e g₁,p₁,f₁.trans h,lt_min y y₁,?_⟩
    intro k i j x H W P l g₀ X C I Y
    by_cases L : (Moment.visits c k j x d).card ≤ J
    · exact (V (H.trans_le (min_le_right _ _)) W (q.relax (min_le_right _ _) P) l g₀ X L I Y).widen h (min_le_right _ _)
    have Z : Moment.visits c k j x d = Moment.visits c k j x R := by
      apply Finset.eq_of_subset_of_card_le _ (C.trans (not_le.mp L))
      intro n z
      exact mem_visits.mpr ⟨(mem_visits.mp z).1,(mem_visits.mp z).2.trans h⟩
    have Ω := F s W (norm_nonneg _)
    obtain ⟨l₁,U,n,M₁,Q,z,_⟩ := Moment.split Ω g₀ l (x:=x)
      (mem_visits.mpr ⟨l.le,I.trans f₁⟩) (mem_visits.mpr ⟨le_rfl,Y.trans f₁⟩)
      (by linarith only [f]) Z
    have L₀ := (mem_visits.mp M₁).1.trans g₀
    have P₁ : dist (Moment.point c k l₁) (Moment.point c k n) ≤ θ := by
      have U₁ := (mem_visits.mp (show l₁ ∈ Moment.visits c k j x d from Z.symm ▸ U)).2
      have N₁ := (mem_visits.mp (show n ∈ Moment.visits c k j x d from Z.symm ▸ M₁)).2
      linarith only [U₁,N₁,show d ≤ θ/2 from min_le_right _ _,
        dist_triangle_right (Moment.point c k l₁) (Moment.point c k n) x]
    obtain ⟨K,B₀⟩ := D (H.trans_le (min_le_left _ _)) W (q.relax (min_le_left _ _) P) Q L₀ z
      (post_size U X o) (post_size M₁ X o) P₁
    have u : 0 ≤ scaleRate c l₁ n := (norm_nonneg _).trans (le_max_left _ _)
    exact ⟨_,U,_,M₁,Q,(mul_le_mul_of_nonneg_right (min_le_left _ _) u).trans K,B₀⟩

public theorem cluster (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (m : 1 ≤ M) (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t)
    (J : ℕ) (p : 0 < R) (o : R ≤ 1) :
    ∃ r ε θ : ℝ, 0 < r ∧ 0 < ε ∧ ε ≤ R ∧ 0 < θ ∧
      ∀ {k i j : ℕ} {x : ℂ}, ‖critical k c‖ < r → Shielded c k B →
      Rings c k M Γ → i < j → j ≤ k → ‖x‖ ≤ T → (Moment.visits c k j x R).card ≤ J →
      dist (Moment.point c k i) x ≤ ε → dist (Moment.point c k j) x ≤ ε →
      Exchange.moves c k j x R θ := by
  exact cluster_via s v b t m (via_rings (M:=M) q).access J p o

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
