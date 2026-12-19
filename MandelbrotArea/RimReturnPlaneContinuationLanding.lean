module

public import MandelbrotArea.RimReturnPlaneContinuationFinite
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
# Bounded derivative returns give fixed contacts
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
namespace Continuation
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}

/-- Normalized returns with controlled derivative and a uniform inverse disk. -/
@[expose] public def landing (c u : ℂ) (d A : ℝ) (x y : ℂ) : Prop :=
  ∃ n, 0 < n ∧ Avoid c u (u*x) n A ∧ ‖deriv ((quad c)^[n]) (u*x)‖ < 10^20 ∧
    ∃ g, Lift c g (u*y) n (‖u‖*(2*d)) ∧ g (u*y) = u*x

public lemma choose_safe (s : InfiniteReturns c) (p : 0 < d) (a : d ≤ ‖o‖) (k : ℕ) (x y : ℂ) :
    ∃ G, Family G (size o d) ∧
      (landing c (critical k c) d A x y → dist y o ≤ d/128 → dist x o ≤ d →
        ∃ n, 0 < n ∧ Safe c (critical k c) o d (size o d) (A/2) n G ∧ G (unit o d y) = x) := by
  by_cases h : landing c (critical k c) d A x y ∧ dist y o ≤ d/128 ∧ dist x o ≤ d
  · obtain ⟨⟨n,r,b,f,g,l,m⟩,j,w⟩ := h
    obtain ⟨G,K,X⟩ := safe_of_landing (s.no_center k) p r j w l m f b
    exact ⟨G,K.family,fun _ _ _ ↦ ⟨n,r,K,X⟩⟩
  obtain ⟨q,e⟩ := size_target o p
  exact ⟨Target o d,target_family e q (a.trans q) p,fun l u v ↦ (h ⟨l,u,v⟩).elim⟩

public theorem at_contact (L : Ultrafilter ι) (s : InfiniteReturns c)
    (p : 0 < d) (a : d ≤ ‖o‖) (r : dist z o < d/128)
    (i : Tendsto P₀ (L:Filter ι) (𝓝 z)) (q : Tendsto V₁ (L:Filter ι) (𝓝 z))
    (h : ∀ᶠ j in (L:Filter ι), landing c (critical (κ₀ j) c) d A (P₀ j) (V₁ j)) :
    unit o d z ∈ contacts (L:Filter ι) c κ₀ o d (A/2) := by
  choose G g H using fun l ↦ choose_safe (A:=A) s p a (κ₀ l) (P₀ l) (V₁ l)
  have P : ∀ᶠ l in (L:Filter ι), ∃ n, 0 < n ∧
      Safe c (critical (κ₀ l) c) o d (size o d) (A/2) n (G l) ∧ G l (unit o d (V₁ l)) = P₀ l := by
    filter_upwards [h,(q.dist tendsto_const_nhds).eventually (ge_mem_nhds r),
      (i.dist tendsto_const_nhds).eventually
        (ge_mem_nhds (show dist z o < d by linarith only [r,p]))] with l b u w
    exact H _ b u w
  obtain ⟨F,f,B,Q⟩ := family_limit L g
  have R : ‖unit o d z‖ ≤ 1/2 := by
    rw [unit_norm _ _ p,div_le_iff₀ p]
    linarith only [r,p]
  refine ⟨mem_closedBall_zero_iff.mpr R,F,⟨f,?_⟩,?_⟩
  · intro ε b
    filter_upwards [P,Q ε b] with l ⟨n,t,v,_⟩ y
    exact ⟨n,t,G l,v,y⟩
  have T : Tendsto (fun l ↦ unit o d (V₁ l)) (L:Filter ι) (𝓝 (unit o d z)) :=
    (q.sub_const _).div_const _
  have U := (B _ (show ‖unit o d z‖ < 1 by linarith only [R])).comp tendsto_id T
  rw [target_unit _ _ p]
  apply tendsto_nhds_unique _ i
  apply U.congr'
  filter_upwards [P] with l ⟨_,_,_,e⟩
  exact e

end Continuation

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
