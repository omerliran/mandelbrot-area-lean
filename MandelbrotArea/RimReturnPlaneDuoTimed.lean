module

public import MandelbrotArea.RimReturnPlaneDuoIsolation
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
# A locally bounded prefix count at a distinguished collision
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

variable {u₀ : ℕ}

public lemma interior_time (l : i < k) (v : k+1 ≤ (u₀+1)*(k+1-i)) :
    FlightInterior.Interior k (i+1) (2*u₀+1) := by
  apply FlightInterior.Interior.of_mul
  have a := Nat.mul_le_mul_left (u₀+1) (show k+1-i ≤ 2*((k+1)-(i+1)) by omega)
  have m := v.trans a
  rw [← Nat.mul_assoc,show (u₀+1)*2 = 2*u₀+1+1 by ring,Nat.mul_sub,
    Nat.succ_mul] at m
  omega

public theorem interior_focus (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ θ r : ℝ, ∃ N : ℕ, ∃ x : ℂ, 0 < θ ∧ 0 < r ∧
      Focused (L:Filter ι) c κ₀ B (T+1) θ
        (fun k i ↦ (visits c k k (Moment.point c k i) r).card ≤ N) x := by
  obtain ⟨d,θ,p,v,F⟩ := Revisit.select b t e u₀
  obtain ⟨r,γ,N,y,_,H⟩ := local_count b (show 1 ≤ T+1 by linarith) v (2*u₀+1)
  let Q := fun k i ↦ (visits c k k (Moment.point c k i) r).card ≤ N
  have U (ε : ℝ) (a : 0 < ε) : ∀ᶠ i in (L:Filter ι), Shielded c (κ₀ i) B ∧
      ∃ j k, Revisit c (κ₀ i) j k (T+1) θ ε ∧ Q (κ₀ i) j := by
    filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w _ (lt_min p a))] with l f
    obtain ⟨i,j,g,u⟩ := F s f (min_le_left _ _)
    exact ⟨f.2.1,i,j,g.relax (min_le_right _ _),(H s f.2.1 le_rfl
      (interior_time (g.first.trans_le g.last) u) g.strong g.bounded).1⟩
  obtain ⟨x,_,J⟩ := focus L U
  exact ⟨θ,r,N,x,v,y,J⟩

public lemma local_bound (p : 0 < R) (h : Focused l c κ₀ B T η
    (fun k i ↦ (visits c k k (Moment.point c k i) R).card ≤ N) x) :
    ∀ᶠ v in l, (visits c (κ₀ v) (κ₀ v) x (R/2)).card ≤ N := by
  filter_upwards [h _ (half_pos p)] with v H
  obtain ⟨_,i,j,_,V,W⟩ := H
  refine le_trans (Finset.card_le_card ?_) V
  intro n a
  obtain ⟨m,b⟩ := mem_visits.mp a
  exact mem_visits.mpr ⟨m,(dist_triangle_right _ _ x).trans (by linarith only [W,b])⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
