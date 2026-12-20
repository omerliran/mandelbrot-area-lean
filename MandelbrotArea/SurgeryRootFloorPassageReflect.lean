module

public import MandelbrotArea.SurgeryRootFloorOuterUniform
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
# Moving the passage to the failed lift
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

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

@[expose] public def PassageSmall (b : ℕ) (B μ τ : ℝ) : Prop :=
  ∀ {c : ℂ} {n t : ℕ} {r : ℝ} {S : Set ℂ},
    c ∉ attracting → 0 < r → n+1 ≤ b*t →
    Passage c (critical n c) t r B → IsPreconnected S → c ∈ S →
    MapsTo ((quad c)^[n]) S (ball (critical n c) (τ*r)) →
    ∀ x ∈ S, dist x c < μ*r^2

public theorem passage_reflect (P : PassageSmall b (2*(B+1)) (μ^2) τ)
    (s : c ∉ attracting) (p : 0 < r) (v : 0 < μ)
    (I : n+1 ≤ (b+1)*t) (H : Passage c (critical n c) t r B)
    (Y : Hit c l k d g z) (u : t < n-k)
    (L : dist (critical l c) (critical n c)+d ≤ r) (J : 4*d ≤ τ*r) :
    t ≤ k ∧ ‖critical (l-k-1) c‖ < μ*r := by
  have W : dist (critical k c) (critical n c) ≤ r := by
    linarith only [L,Y.interior,dist_triangle (critical k c) (critical l c) (critical n c)]
  refine ⟨le_of_not_gt fun q ↦ by linarith only [W,p,H.2.1 _ q],?_⟩
  rw [Nat.succ_mul] at I
  have F : IsPreconnected (g '' Renorm.disk) :=
    (convex_ball (0:ℂ) 1).isPreconnected.image _ Y.chart.ana.continuousOn
  have D : MapsTo ((quad c)^[k]) (g '' Renorm.disk) (ball (critical k c) (τ*(r/2))) := by
    intro y w
    rw [mem_ball]
    have G := mem_ball.mp (contact_image Y w)
    linarith only [G,J,Y.interior,dist_triangle_right ((quad c)^[k] y) (critical k c) (critical l c)]
  have Z := P s (half_pos p) (show k+1 ≤ b*t by omega) (H.shift p W) F
    ⟨z,Y.inside,Y.reaches⟩ D (g 0) ⟨0,Charts.center_mem,rfl⟩
  have j := Y.prior
  rw [Y.base,show l-k = l-k-1+1 by omega,square_distance,← mul_pow] at Z
  have Y₀ := lt_of_pow_lt_pow_left₀ 2 (by positivity) Z
  linarith only [Y₀,mul_pos v p]

end
end MandelbrotArea.Periods.Surgery.RootFloor
