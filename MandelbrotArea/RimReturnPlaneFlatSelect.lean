module

public import MandelbrotArea.RimReturnPlaneFlatFinite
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
# Bounded clusters and variable tolerances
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

/-- Find a first pair in any bounded cluster, with a separation radius
from a fixed finite list. The test tolerance may depend on the separation. -/
public theorem select (s : InfiniteReturns c) (b : 1 ≤ B) (_t : 1 ≤ T)
    {Q : ℝ → ℕ → ℕ → ℕ → Prop}
    (H : ∀ σ : ℝ, 0 < σ → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ ⦃k i j : ℕ⦄,
      Shielded c k B → Duo.Pair c k i j (T+1) σ ε → Q C k i j)
    (N : ℕ) (p : 0 < R) (o : R ≤ 1) :
    ∃ P ε : ℝ, 0 < P ∧ 0 < ε ∧ ε ≤ R ∧
      ∀ ⦃k i j : ℕ⦄ ⦃x : ℂ⦄, Shielded c k B → Hit c k i j x T ε →
        (Moment.visits c k j x R).card ≤ N →
        ∃ n ∈ Moment.visits c k j x R, ∃ m ∈ Moment.visits c k j x R,
          n < m ∧ ∃ C : ℝ, 0 < C ∧ C ≤ P ∧ Q C k n m := by
  induction N generalizing R with
  | zero =>
    refine ⟨1,R,one_pos,p,le_rfl,?_⟩
    intro k i j x _ h J
    exact ((Finset.card_pos.mpr ⟨i,mem_visits.mpr ⟨h.first.le,h.left⟩⟩).not_ge J).elim
  | succ N ih =>
    obtain ⟨A,g,F⟩ := FlightWindow.source b
    have l := one_pos.trans_le g
    let σ := min (1/A) (R/2)
    have z : 0 < σ := by unfold σ; positivity
    obtain ⟨C,ε,c₀,a,G⟩ := H σ z
    let d := min (R/2) (min (σ/4) (ε/(2*A)))
    have h : 0 < d := by unfold d; positivity
    have L : 2*d ≤ R := by linarith only [show d ≤ R/2 from min_le_left _ _]
    have P : 4*d ≤ σ := by
      linarith only [show d ≤ σ/4 from (min_le_right _ _).trans (min_le_left _ _)]
    have U : 2*d*A ≤ ε := by
      have w : d ≤ ε/(2*A) := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp w]
    have W : d ≤ R := by linarith only [h,L]
    obtain ⟨P₀,e,u,y,J,E⟩ := ih h (W.trans o)
    refine ⟨max P₀ C,e,u.trans_le (le_max_left ..),y,J.trans W,?_⟩
    intro k i j x S X V
    by_cases w : (Moment.visits c k j x d).card ≤ N
    · obtain ⟨n,t₀,m,t₁,v,D,d₀,d₁,Y⟩ := E S X w
      exact ⟨n,Duo.smaller W t₀,m,Duo.smaller W t₁,v,D,d₀,d₁.trans (le_max_left ..),Y⟩
    have Z := Finset.eq_of_subset_of_card_le (Duo.smaller W) (V.trans (not_le.mp w))
    obtain ⟨n,f,m,j₀,Y⟩ := (X.relax J).extract (F s S (norm_nonneg _)) L o P U Z
    exact ⟨n,f,m,j₀,Y.first,C,c₀,le_max_right ..,G S Y⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
