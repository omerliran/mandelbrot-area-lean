module

public import MandelbrotArea.RimReturnPlaneFlightScatter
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
# Uniform clearance of a compact set off the limiting postcritical set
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
public theorem post_closed : IsClosed (postLimit l c κ₀) := by
  rw [← closure_subset_iff_isClosed]
  intro z v ε p
  obtain ⟨x,m,i⟩ := Metric.mem_closure_iff.mp v (ε/2) (half_pos p)
  filter_upwards [m _ (half_pos p)] with a h
  obtain ⟨j,b⟩ := h
  exact ⟨j,by linarith only [b,i,dist_triangle_right (critical j c/critical (κ₀ a) c) z x]⟩

/-- Every compact set off the limiting closed set has eventual uniform clearance
from all rescaled posts, even though their time indices have no common bound. -/
public theorem clear_compact (L : Ultrafilter ι) (k : IsCompact S)
    (u : S ⊆ (postLimit (L:Filter ι) c κ₀)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in (L:Filter ι), ∀ z ∈ S, ∀ j : ℕ,
      δ ≤ dist (critical j c / critical (κ₀ i) c) z := by
  let U := fun z i ε ↦ ∀ j : ℕ, ε ≤ dist (critical j c / critical (κ₀ i) c) z
  apply uniform_compact (U:=U) k
  intro z m
  have v : z ∉ postLimit (L:Filter ι) c κ₀ := u m
  obtain ⟨w,e,f⟩ := not_forall.mp v |>.imp fun _ g ↦ not_imp.mp g
  refine ⟨w/2,half_pos e,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr f] with i h
  intro y a ε j n
  have g : w < dist (critical n c / critical (κ₀ i) c) z :=
    lt_of_not_ge (fun q ↦ h ⟨n,q⟩)
  linarith only [g,j,mem_ball.mp a,dist_triangle (critical n c / critical (κ₀ i) c) y z]

public lemma dilate_dist (u x y : ℂ) : dist (u*x) (u*y) = dist x y * ‖u‖ := by
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,mul_comm]

public lemma scale_clear (v : u ≠ 0) (g : ∀ i : ℕ, δ ≤ dist (critical i c/u) z)
    (b : 2048*α ≤ δ) :
    Sweep.Branches.Power.Arc.Clear c (u*z) n (Real.sqrt ‖u‖) α := by
  intro i _
  have e := dilate_dist u (critical i c/u) z
  rw [mul_div_cancel₀ _ v] at e
  rw [e,Real.sq_sqrt (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (b.trans (g i)) (norm_nonneg _)

public lemma move_disk (p : 0 < d) (e : 0 < ‖u‖) (v : d ≤ ‖o‖)
    (a : dist o y < d/1000000000)
    (D : WideFlat.DiskAt c (u*o) n (d/‖o‖*‖u*o‖) (θ/d)) :
    Extension.Disk c (u*y) n (Real.sqrt ‖u‖) (d/1000000000) θ := by
  have j := p.trans_le v
  have J : d/‖o‖*‖u*o‖ = d*‖u‖ := by rw [norm_mul,mul_comm ‖u‖,← mul_assoc,div_mul_cancel₀ _ j.ne']
  rw [J] at D
  intro z Z
  rw [mem_closedBall,Real.sq_sqrt e.le] at Z
  rw [Real.sq_sqrt e.le,← div_mul_cancel₀ θ p.ne',mul_assoc]
  apply D z
  rw [mem_closedBall]
  have b := dist_triangle_right z (u*o) (u*y)
  rw [dilate_dist] at b
  linarith only [Z,b,mul_lt_mul_of_pos_right a e,mul_pos p e]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
