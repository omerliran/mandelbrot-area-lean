module

public import MandelbrotArea.RimReturnPlaneDuoExtract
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
# Coverage from two successive clusters without a velocity condition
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

variable {S₀ : ℝ → ℕ → Prop}

/-- Both clusters may contain other visits, with just a bound on their total
number. Shrink both neighborhoods at each induction step. -/
public theorem exclude (s : InfiniteReturns c) (v : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (q : Access c 1 S₀) (N : ℕ) (p : 0 < R) (o : R ≤ 1) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ε ≤ R ∧
    ∀ {k i j n m : ℕ} {x y : ℂ}, ‖critical k c‖ < r → Shielded c k B → S₀ r k →
      Successive c k i j n m x y T R ε N → False := by
  induction N generalizing R with
  | zero =>
    refine ⟨1,R,one_pos,p,le_rfl,?_⟩
    intro k i j n m x y _ _ _ h
    have g : 0 < (visits c k j x R).card :=
      Finset.card_pos.mpr ⟨i,mem_visits.mpr ⟨h.left.first.le,h.left.left⟩⟩
    have := h.count
    omega
  | succ N ih =>
    obtain ⟨A,g,F⟩ := FlightWindow.source b
    have l := one_pos.trans_le g
    let σ := min (1/A) (R/2)
    have z : 0 < σ := by unfold σ; positivity
    obtain ⟨r,ε,u,a,H⟩ := Duo.separate s v b (by linarith only [t] : 1 ≤ T+1) z q
    let d := min (R/2) (min (σ/4) (ε/(2*A)))
    have h : 0 < d := by unfold d; positivity
    have L : 2*d ≤ R := by linarith only [show d ≤ R/2 from min_le_left _ _]
    have P : 4*d ≤ σ := by
      linarith only [show d ≤ σ/4 from (min_le_right _ _).trans (min_le_left _ _)]
    have U : 2*d*A ≤ ε := by
      have w : d ≤ ε/(2*A) := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp w]
    have W : d ≤ R := by linarith only [h,L]
    obtain ⟨r₀,e,i₀,e₀,E,Q⟩ := ih h (W.trans o)
    refine ⟨min r r₀,e,lt_min u i₀,e₀,E.trans W,?_⟩
    intro k i j n m x y Y V J X
    by_cases w : (visits c k j x d).card + (visits c k m y d).card ≤ N
    · exact Q (Y.trans_le (min_le_right _ _)) V (q.relax (min_le_right _ _) J)
        ⟨X.left,X.right,fun _ a ↦ X.order _ (smaller W a),w⟩
    obtain ⟨D₁,D₂⟩ := X.stable W (Nat.lt_iff_add_one_le.mp (lt_of_not_ge w))
    have Ω := F s V (norm_nonneg _)
    obtain ⟨i₁,_,j₁,f,C₁⟩ := (X.left.relax E).extract Ω L o P U D₁
    obtain ⟨i₂,M,j₂,_,C₂⟩ := (X.right.relax E).extract Ω L o P U D₂
    exact H (Y.trans_le (min_le_left _ _)) V (q.relax (min_le_left _ _) J)
      C₁ C₂ ((mem_visits.mp f).1.trans (X.order _ M))

@[expose] public def Two (c : ℂ) (B T R : ℝ) (N : ℕ) (ε : ℝ) (k : ℕ) :=
  ‖critical k c‖ < ε ∧ Shielded c k B ∧
    ∃ i j n m : ℕ, ∃ x y : ℂ, Successive c k i j n m x y T R ε N

public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (q : Access c 1 S₀)
    (w : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, S₀ ε k ∧ Two c B T R N ε k) : Ample c := by
  by_contra v
  obtain ⟨r,ε,u,d,_,H⟩ := exclude s v b t q N (lt_min p one_pos) (min_le_right _ _)
  obtain ⟨k,g,y,h,i,j,n,m,x,z,W⟩ := w _ (lt_min u d)
  exact H (y.trans_le (min_le_left _ _)) h (q.relax (min_le_left _ _) g)
    (W.relax (min_le_right _ _) (min_le_left _ _))

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
