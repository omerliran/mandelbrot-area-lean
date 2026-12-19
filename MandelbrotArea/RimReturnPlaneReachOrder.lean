module

public import MandelbrotArea.RimReturnPlaneReachFold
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
# A strong ordered pair for every isolated nonzero prefix location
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
namespace Reach

open Duo
variable {Q : ℕ → ℕ → Prop}

public theorem visits_near (L : Ultrafilter ι) (u : y ≠ 0)
    (h : y ∉ clear (L:Filter ι) c κ₀) (e : 0 < ε) :
    ∀ᶠ i in (L:Filter ι), ∃ j ≤ κ₀ i, dist (Moment.point c (κ₀ i) j) y ≤ ε := by
  apply Ultrafilter.frequently_iff_eventually.mp
  intro w
  apply h
  refine ⟨min ε ‖y‖,lt_min e (norm_pos_iff.mpr u),?_⟩
  filter_upwards [w] with i g
  refine ⟨min_le_right _ _,fun j v ↦ (min_le_left _ _).trans ?_⟩
  exact le_of_not_gt fun f ↦ g ⟨j,Nat.le_of_lt_succ v,f.le⟩

public theorem early (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Focused (L:Filter ι) c κ₀ B T η Q x)
    (u : y ≠ 0) (m : y ∉ clear (L:Filter ι) c κ₀) (a : 0 < ε) :
    ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧ ∃ i j : ℕ,
      i ≤ j ∧ j ≤ κ₀ v ∧ dist (Moment.point c (κ₀ v) i) y ≤ ε ∧
      dist (Moment.point c (κ₀ v) j) x ≤ ε := by
  let d := ‖y‖+1
  have p : 0 < d := by unfold d; positivity
  obtain ⟨δ,q,F⟩ := fold b t e (show 0 < ε/(2*d) by positivity)
  filter_upwards [visits_near L u m (lt_min one_pos (half_pos a)),
    h _ (lt_min q (half_pos a))] with v z H
  obtain ⟨n,n₀,n₁⟩ := z
  obtain ⟨w,i,j,g,_,f⟩ := H
  obtain ⟨k,l,r⟩ := F s w (g.relax (min_le_left _ _)) n₀
  have Z := mul_le_mul_of_nonneg_left (nearby (n₁.trans (min_le_left _ _)))
    (show 0 ≤ ε/(2*d) by positivity)
  have E : ε/(2*d)*d = ε/2 := by field_simp
  have N : dist (Moment.point c (κ₀ v) n) (Moment.point c (κ₀ v) k) ≤ ε/2 :=
    r.trans (Z.trans_eq E)
  refine ⟨w,k,j,l,g.last,?_,?_⟩
  · exact (dist_triangle_left _ _ (Moment.point c (κ₀ v) n)).trans (by
      linarith only [N,n₁.trans (min_le_right _ _)])
  exact (dist_triangle _ (Moment.point c (κ₀ v) i) _).trans (by
    linarith only [f.trans (min_le_right _ _),g.gap.trans (min_le_right _ _)])

public theorem isolated_ordered (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Focused (L:Filter ι) c κ₀ B T η Q x)
    (i : Isolated (clear (L:Filter ι) c κ₀) x)
    (u : y ≠ 0) (m : Isolated (clear (L:Filter ι) c κ₀) y) :
    ∃ δ : ℝ, 0 < δ ∧ ordered (L:Filter ι) c κ₀ B δ y x := by
  obtain ⟨r,α,_,p,g,H⟩ := isolated_count s b i
  obtain ⟨R,β,_,v,j,J⟩ := isolated_count s b m
  refine ⟨min α β,lt_min g j,fun ε a ↦ ?_⟩
  filter_upwards [H,J,early L s b t e h u m.1 (lt_min a (lt_min p v))] with n V W E
  obtain ⟨d,k,l,k₀,l₀,k₁,l₁⟩ := E
  exact ⟨d,k,l,k₀,l₀,(min_le_right _ _).trans ((W d).2 k (mem_visits.mpr
    ⟨k₀.trans l₀,k₁.trans ((min_le_right _ _).trans (min_le_right _ _))⟩)),
    (min_le_left _ _).trans ((V d).2 l (mem_visits.mpr
      ⟨l₀,l₁.trans ((min_le_right _ _).trans (min_le_left _ _))⟩)),
    k₁.trans (min_le_left _ _),l₁.trans (min_le_left _ _)⟩

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
