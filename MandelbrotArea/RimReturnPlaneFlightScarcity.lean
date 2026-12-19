module

public import MandelbrotArea.RimReturnPlaneFlightOrigin
public import MandelbrotArea.RimReturnPlaneFlightRange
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
# Disks nearly fixed by a long iterate force a radial interval of posts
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
open Rescaling.Span
variable {α₀ β₀ γ₀ : ℝ}

/-- Every projected interval of the given width, with center and
radius in the specified bounded range, has a common gap size. -/
@[expose] public def GapAt (c : ℂ) (k : ℕ) (t ε : ℝ) :=
  ∀ x : ℂ, ∀ r : ℝ, 0 ≤ r → ‖x‖+r ≤ 1/t →
    ∃ a ∈ Icc r (r+t), ∀ i : ℕ, ε ≤ |dist (critical i c / critical k c) x - a|

@[expose] public def Gaps (c : ℂ) (k : ℕ) (Γ : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → GapAt c k t (Γ t)

@[expose] public def width (o : ℂ) (d : ℝ) := min (1/(1+‖o‖)) (d/1000000000)

public lemma width_pos (o : ℂ) (p : 0 < d) : 0 < width o d := by unfold width; positivity

public lemma width_le (o : ℂ) (d : ℝ) : width o d ≤ 1 :=
  (min_le_left _ _).trans (one_div_le_one_div_of_le one_pos
    (le_add_of_nonneg_right (norm_nonneg o)) |>.trans (by norm_num))

public lemma sweep_out (u : ℂ) (a : ℝ) (g : ∀ i : ℕ, γ₀ ≤ |‖critical i c/u‖-a|)
    (v : u ≠ 0) (z : ℂ) (e : z ∈ sphere (0:ℂ) (‖u‖*a)) (n : ℕ)
    (q : 2048*α₀ ≤ γ₀) :
    Sweep.Branches.Power.Arc.Clear c z n (Real.sqrt ‖u‖) α₀ := by
  intro i _
  have w := g i
  have h := norm_pos_iff.mpr v
  rw [norm_div,div_sub' h.ne',abs_div,abs_of_pos h,le_div_iff₀ h] at w
  rw [Real.sq_sqrt h.le]
  have U := mem_sphere_zero_iff_norm.mp e
  have b := abs_norm_sub_norm_le (critical i c) z
  rw [U,← dist_eq_norm] at b
  exact (mul_le_mul_of_nonneg_right q h.le).trans (w.trans b)

public lemma circle_disk (p : 0 < d) (e : 0 < ‖u‖) (v : d ≤ ‖o‖)
    (a : ‖o‖ ≤ R) (b : R ≤ ‖o‖+d/1000000000)
    (D : WideFlat.DiskAt c (u*o) n (d/‖o‖*‖u*o‖) (θ/d)) :
    ∃ y ∈ sphere (0:ℂ) (‖u‖*R),
      Extension.Disk c y n (Real.sqrt ‖u‖) (d/1000000000) θ := by
  have j := p.trans_le v
  obtain ⟨y,m,H⟩ := shift_circle (z:=u*o) (x:=0) (t:=‖u‖*‖o‖) (r:=‖u‖*R)
    (by rw [mem_sphere,dist_zero_right,norm_mul]) (mul_pos e j)
    (mul_nonneg e.le (j.le.trans a))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left a e.le))] at H
  have J : d/‖o‖*‖u*o‖ = d*‖u‖ := by rw [norm_mul,mul_comm ‖u‖,← mul_assoc,div_mul_cancel₀ _ j.ne']
  rw [J] at D
  refine ⟨y,m,?_⟩
  intro z Z
  rw [mem_closedBall,Real.sq_sqrt e.le] at Z
  rw [Real.sq_sqrt e.le,← div_mul_cancel₀ θ p.ne',mul_assoc]
  exact D z (mem_closedBall.mpr (by
    linarith only [Z,H,dist_triangle z y (u*o),mul_le_mul_of_nonneg_left b e.le,
      mul_pos p e]))

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
