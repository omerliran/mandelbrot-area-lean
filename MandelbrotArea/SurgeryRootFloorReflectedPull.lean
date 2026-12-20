module

public import MandelbrotArea.SurgeryRootFloorBlockSelect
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
# Lifting a whole connected set at a critical obstruction
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

/-- Uniform continuity for the component of the pullback through
the critical value. The scale r and time t can vary freely. -/
@[expose] public def PullSmall (b : ℕ) (h μ τ : ℝ) : Prop :=
  ∀ {c : ℂ} {n t : ℕ} {r : ℝ} {S : Set ℂ},
    c ∉ attracting → 0 < r → n+1 ≤ b*t →
    (∀ i < t, 4*r ≤ ‖critical i c‖) → ‖critical n c‖+h*r ≤ 3*r →
    IsPreconnected S → c ∈ S →
    MapsTo ((quad c)^[n]) S (ball (critical n c) (τ*r)) →
    ∀ x ∈ S, dist x c < μ*r^2

public lemma contact_image (Y : Hit c l k d g z) :
    MapsTo ((quad c)^[k]) (g '' Renorm.disk) (ball (critical l c) d) := by
  rintro _ ⟨w,v,rfl⟩
  exact (coord_at Y.chart v).1

/-- At a failed lift, a small connected pullback through c forces
a small visit at the complementary time. No earlier inverse at c
is assumed. -/
public theorem reflected_pull (P : PullSmall b (h/2) (μ^2) τ)
    (s : c ∉ attracting) (p : 0 < r) (v : 0 < μ)
    (I : n+1 ≤ (b+1)*t) (H : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (A : ‖critical n c‖+h*r ≤ 3*r)
    (Y : Hit c l k d g z) (u : t < n-k)
    (L : dist (critical l c) (critical n c) + d ≤ h/2*r) (J : 2*d ≤ τ*r) :
    t ≤ k ∧ ‖critical (l-k-1) c‖ < μ*r := by
  have B : dist (critical k c) (critical n c) ≤ h/2*r := by
    linarith only [L,Y.interior,dist_triangle (critical k c) (critical l c) (critical n c)]
  have h₀ : 0 < h/2*r := Y.chart.pos.trans_le
    ((le_add_of_nonneg_left dist_nonneg).trans L)
  have W : ‖critical k c‖+h/2*r ≤ 3*r := by
    rw [dist_eq_norm] at B
    linarith only [A,B,norm_le_norm_sub_add (critical k c) (critical n c)]
  refine ⟨le_of_not_gt fun q ↦ by linarith only [W,h₀,p,H _ q],?_⟩
  rw [Nat.succ_mul] at I
  have F : IsPreconnected (g '' Renorm.disk) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image _ Y.chart.ana.continuousOn
  have D : MapsTo ((quad c)^[k]) (g '' Renorm.disk) (ball (critical k c) (τ*r)) := by
    intro y w
    rw [mem_ball]
    have G := mem_ball.mp (contact_image Y w)
    linarith only [G,J,Y.interior,dist_triangle_right ((quad c)^[k] y) (critical k c) (critical l c)]
  have Z := P s p (show k+1 ≤ b*t by omega) H W F ⟨z,Y.inside,Y.reaches⟩ D
    (g 0) ⟨0,Charts.center_mem,rfl⟩
  have j := Y.prior
  rw [Y.base,show l-k = l-k-1+1 by omega,square_distance,← mul_pow] at Z
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) Z

end
end MandelbrotArea.Periods.Surgery.RootFloor
