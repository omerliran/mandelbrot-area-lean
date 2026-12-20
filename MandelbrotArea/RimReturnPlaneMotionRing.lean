module

public import MandelbrotArea.RimReturnPlaneMotionCompact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.Module.Cardinality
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
# An annulus of admissible targets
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
/-- A circle and a closed annulus around it avoiding an arbitrary
closed countable subset of the plane. -/
public lemma target_ring (u : IsOpen S) (v : Sᶜ.Countable) (x : ℂ) (p : 0 < R) :
    ∃ r t d : ℝ, 0 < r ∧ r < t ∧ t < R ∧ 0 < d ∧
      ∃ K : Set ℂ, IsCompact K ∧ K ⊆ S ∧
        ∀ y : ℂ, dist y x ≤ d → ∀ z : ℂ, ‖z‖ ∈ Icc r t → y+z ∈ K := by
  let W := closedBall x R ∩ Sᶜ
  let U := (fun z ↦ dist z x) '' W
  have A : U.Countable := (v.mono (inter_subset_right (s:=closedBall x R))).image _
  have B : IsClosed U := ((isCompact_closedBall x R).inter_right u.isClosed_compl).image
    (continuous_id.dist continuous_const) |>.isClosed
  obtain ⟨b,w,a,h⟩ := (A.dense_compl ℝ).exists_between p
  obtain ⟨e,g,E⟩ := Metric.mem_nhds_iff.mp (B.isOpen_compl.mem_nhds w)
  let d := min (min b (R-b)) e/4
  have D : 0 < d := div_pos (lt_min (lt_min a (sub_pos.mpr h)) g) (by norm_num)
  have J : 4*d ≤ b := by
    unfold d
    linarith only [min_le_left (min b (R-b)) e,min_le_left b (R-b)]
  have H : 4*d ≤ R-b := by
    unfold d
    linarith only [min_le_left (min b (R-b)) e,min_le_right b (R-b)]
  have G : 4*d ≤ e := by unfold d; linarith only [min_le_right (min b (R-b)) e]
  refine ⟨b-d,b+d,d,by linarith,by linarith,by linarith,D,
    closedBall x (b+2*d) ∩ (ball x (b-2*d))ᶜ,
    (isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl,?_,?_⟩
  · rintro z ⟨m,n⟩
    have T := mem_closedBall.mp m
    have V := not_lt.mp (mt mem_ball.mpr n)
    by_contra N
    have F : dist z x ∈ U := ⟨z,⟨mem_closedBall.mpr (by linarith),N⟩,rfl⟩
    apply E _ F
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [T,V,G,D]
  intro y k z l
  have V : dist (y+z) y = ‖z‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  constructor
  · exact mem_closedBall.mpr (by linarith only [dist_triangle (y+z) y x,V,k,l.2])
  exact fun n ↦ by
    linarith only [dist_triangle_right (y+z) y x,mem_ball.mp n,k,l.1,V]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
