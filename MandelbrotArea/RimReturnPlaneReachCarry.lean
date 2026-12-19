module

public import MandelbrotArea.RimReturnPlaneReachCompare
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
# Strong visits link punctured neighborhoods without a rate assumption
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

/-- A source position y and a later position x are approximated by
strong visits in the same prefix, at every fixed resolution. -/
@[expose] public def ordered (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (B η : ℝ) (y x : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧ ∃ i j : ℕ, i ≤ j ∧ j ≤ κ₀ v ∧
    η ≤ ‖dyn c (i+1)‖ ∧ η ≤ ‖dyn c (j+1)‖ ∧
    dist (Moment.point c (κ₀ v) i) y ≤ ε ∧ dist (Moment.point c (κ₀ v) j) x ≤ ε

public lemma narrow (p : 0 < r) (a : 1 ≤ T) :
    ∃ v : ℝ, 0 < v ∧ 16*v ≤ 1 ∧ 8*v*T < r := by
  have w := one_pos.trans_le a
  let v := min (1/16) (r/(16*T))
  have g : v ≤ r/(16*T) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at g
  exact ⟨v,by unfold v; positivity,by linarith only [show v ≤ 1/16 from min_le_left _ _],
    by linarith only [g,p]⟩

public lemma nearby (h : dist z x ≤ 1) : ‖z‖ ≤ ‖x‖+1 := by
  rw [dist_eq_norm] at h
  linarith only [h,(abs_le.mp (abs_norm_sub_norm_le z x)).2]

public theorem ordered.links (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < η)
    (g : ordered l c κ₀ B η y x) : Reach.links l c κ₀ y x := by
  intro r u
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  let T := max (‖x‖+1) (‖y‖+1)
  have t : 1 ≤ T := (le_add_of_nonneg_left (norm_nonneg _)).trans (le_max_left _ _)
  have t₀ := one_pos.trans_le t
  have a₀ := one_pos.trans_le a
  obtain ⟨ν,e,v,j⟩ := narrow (half_pos u) t
  let d := ν*η/(16*T*A)
  have D : 0 < d := by unfold d; positivity
  refine ⟨d/2,half_pos D,?_⟩
  intro z m h
  let q := dist z y
  have M : 0 < q := m
  obtain ⟨μ,o,l₀,H⟩ := narrow (half_pos M) t
  let K := μ*η/(16*T*A)
  have K₀ : 0 < K := by unfold K; positivity
  apply shifted_reach s (half_pos K₀) (show 0 < q/4 by positivity)
  filter_upwards [g _ (lt_min one_pos (lt_min (by positivity : 0 < q/4)
    (lt_min (half_pos u) (half_pos K₀))))] with n f w m₀
  obtain ⟨a₁,i,j',i₀,j₀,c₁,c₂,c₃,c₄⟩ := f
  obtain ⟨a₃,y₃,-⟩ := (le_min_iff.mp c₃).imp_right le_min_iff.mp
  have d₃ := (nearby a₃).trans (le_max_right (‖x‖+1) _)
  obtain ⟨a₄,_,b₄,d₄⟩ := (le_min_iff.mp c₄).imp_right
    (fun w ↦ (le_min_iff.mp w).imp_right le_min_iff.mp)
  have f₄ := (nearby a₄).trans (le_max_left _ (‖y‖+1))
  have M₀ := mem_closedBall.mp m₀
  change dist z y ≤ d/2 at h
  have J : dist w (Moment.point c (κ₀ n) i) ≤ d := by
    unfold q at M₀ y₃
    linarith only [M₀,y₃,h,D,dist_triangle w z (Moment.point c (κ₀ n) i),
      dist_triangle_right z (Moment.point c (κ₀ n) i) y]
  have Y : 8*μ*T < dist w (Moment.point c (κ₀ n) i) := by
    unfold q at M₀ y₃ H
    linarith only [H,M₀,y₃,dist_triangle z (Moment.point c (κ₀ n) i) y,
      dist_triangle_left z (Moment.point c (κ₀ n) i) w]
  obtain ⟨y₀,y₁⟩ := compare t a e v (F s a₁ (norm_nonneg _)) i₀ j₀ c₁ c₂ d₃ f₄ J o l₀ Y
  let Z := (quad c)^[j'-i] (critical (κ₀ n) c*w)/critical (κ₀ n) c
  change K < dist Z _ at y₀
  refine ⟨j'-i,(Nat.sub_le _ _).trans j₀,?_,?_⟩
  · linarith only [y₀,d₄,dist_triangle_right Z (Moment.point c (κ₀ n) j') x]
  linarith only [y₁,b₄,j,dist_triangle Z (Moment.point c (κ₀ n) j') x]

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
