module

public import MandelbrotArea.RimReturnPlaneDuoShallow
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
# At close revisits all new limiting posts require unbounded depth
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

/-- A close pair with strong first visit at arbitrarily high accuracy.
No control of velocities, geometric limit, or number of visits is included. -/
@[expose] public def Fine (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (B T η : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
    ∃ i j, Revisit c (κ₀ v) i j T η ε

public lemma Revisit.relax (s : Revisit c k i j T η ε) (v : ε ≤ δ) :
    Revisit c k i j T η δ :=
  ⟨s.first,s.last,s.strong,s.bounded,s.next,s.gap.trans v⟩

public theorem interior_fine {u₀ : ℕ} (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι),
      InteriorTrial c B T R η u₀ ε (κ₀ i)) :
    ∃ θ : ℝ, 0 < θ ∧ Fine (L:Filter ι) c κ₀ B (T+1) θ := by
  obtain ⟨d,θ,p,v,F⟩ := Revisit.select b t e u₀
  refine ⟨θ,v,?_⟩
  intro ε q
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp (w _ (lt_min p q))] with k h
  obtain ⟨i,j,g,_⟩ := F s h (min_le_left _ _)
  exact ⟨h.2.1,i,j,g.relax (min_le_right _ _)⟩

public lemma deep_inside :
    deepLimit l c κ₀ ⊆ domain l c κ₀ (fun v ↦ κ₀ v+1) := by
  rintro z ⟨_,q,h⟩
  obtain ⟨ε,p,H⟩ := h 1
  refine ⟨_,lt_min p (norm_pos_iff.mpr q),?_⟩
  filter_upwards [H] with v y
  refine ⟨min_le_right _ _,?_⟩
  intro n g
  by_contra! w
  obtain ⟨i,j,a,_⟩ := y n (w.le.trans (min_le_left _ _))
  omega

public theorem Fine.after (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Fine l c κ₀ B T η)
    (g : x ∈ domain l c κ₀ (fun v ↦ κ₀ v+1)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ A : ℝ, ∀ᶠ v in l, ∀ n : ℕ,
      dist (Moment.point c (κ₀ v) n) x ≤ ρ → After c (κ₀ v) A n := by
  obtain ⟨r,p,U⟩ := g
  let M := ‖x‖+r+1
  have y : 1 ≤ M := by unfold M;linarith only [norm_nonneg x,p]
  have m := one_pos.trans_le y
  refine ⟨r/2,half_pos p,?_⟩
  intro A
  obtain ⟨d,C,Q,P,H⟩ := Revisit.shallow_shadow b (b.trans (le_max_left B A)) y t e
  let ε := min d (r/(4*C*M))
  have w : 0 < ε := lt_min Q (by positivity)
  have z : C*ε*M ≤ r/4 := by
    have J : ε ≤ r/(4*C*M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : 0 < 4*C*M)] at J
    linarith only [J]
  filter_upwards [U,h ε w] with v V Y n Z
  obtain ⟨k,i,j,J⟩ := Y
  rcases split_time k (le_max_left B A) n with f|⟨q,a,u,o,g₀,j₀⟩
  · have D : ‖Moment.point c (κ₀ v) n‖ ≤ M := by
      have K := dist_triangle (Moment.point c (κ₀ v) n) x 0
      rw [dist_zero_right,dist_zero_right] at K
      unfold M
      linarith only [K,Z,p]
    have D' := D
    rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at D'
    obtain ⟨l,L,E⟩ := H s k J w (min_le_left _ _) f D'
    have A₁ := E.trans ((mul_le_mul_of_nonneg_left D (mul_pos P w).le).trans z)
    have W : r ≤ dist (Moment.point c (κ₀ v) l) x := V.2 l (Nat.lt_succ_of_le L)
    linarith only [p,W,Z,A₁,dist_triangle_left (Moment.point c (κ₀ v) l) x
      (Moment.point c (κ₀ v) n)]
  exact ⟨q,a,u,o,g₀,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_max_right B A) dist_nonneg) j₀⟩

public theorem Fine.deep (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (h : Fine l c κ₀ B T η) [l.NeBot] :
    deepLimit l c κ₀ = postLimit l c κ₀ ∩ domain l c κ₀ (fun v ↦ κ₀ v+1) := by
  refine Subset.antisymm (fun _ m ↦ ⟨m.1,deep_inside m⟩) ?_
  rintro x ⟨z,d⟩
  obtain ⟨ρ,p,H⟩ := h.after s b t e d
  obtain ⟨r,q,V⟩ := d
  exact ⟨z,norm_pos_iff.mp (q.trans_le V.exists.choose_spec.1),fun A ↦ ⟨ρ,p,H A⟩⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
