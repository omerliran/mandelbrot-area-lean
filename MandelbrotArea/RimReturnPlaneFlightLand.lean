module

public import MandelbrotArea.RimReturnPlaneFlightFixed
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
# A common inverse disk through each early return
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
public lemma lift (p : 0 < d) (u : 0 < n) (h : (quad c)^[n] z = w)
    (a : ∀ i < n, d ≤ dist (critical i c) w) :
    ∃ g, Lift c g w n d ∧ g w = z := by
  obtain ⟨G,H,b⟩ := land p h a
  let affine := fun y : ℂ ↦ (y-w)/(d:ℂ)
  have v := Complex.ofReal_ne_zero.mpr p.ne'
  have e : MapsTo affine (ball w d) Renorm.disk := by
    intro y m
    apply mem_ball_zero_iff.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,← dist_eq_norm]
    exact mem_ball.mp m
  refine ⟨G ∘ affine,⟨u,p,?_,?_⟩,by simpa [affine] using b⟩
  · intro y m
    exact (H.ana _ (e m)).comp ((analyticAt_id.sub analyticAt_const).div analyticAt_const v)
  intro y m
  rw [comp_apply,H.solves _ (e m)]
  unfold affine
  rw [mul_div_cancel₀ _ v,add_sub_cancel]

public lemma scale_dist (u z w : ℂ) :
    dist (z/u) (w/u) = dist z w/‖u‖ := by
  rw [dist_eq_norm,← sub_div,norm_div,dist_eq_norm]

public lemma early (v : u ≠ 0) (p : 0 < d) (l : 0 < n) (e : n ≤ k)
    (g : (quad c)^[n] z = w) (q : dist w (u*y) ≤ ‖u‖*d)
    (m : ∀ j ≤ k, 2*d ≤ dist (critical j c/u) y) :
    ∃ f, Lift c f w n (‖u‖*d) ∧ f w = z := by
  have b := norm_pos_iff.mpr v
  apply lift (mul_pos b p) l g
  intro i j
  have h := m i (j.le.trans e)
  rw [Plane.shifted v,le_div_iff₀ b] at h
  linarith only [h,q,dist_triangle (critical i c) w (u*y)]

public lemma Lift_small (h : Lift c f w n R) (p : 0 < d) (l : d ≤ R) :
    Lift c f w n d :=
  ⟨h.pos,p,h.ana.mono (ball_subset_ball l),fun _ b ↦ h.inv _ (ball_subset_ball l b)⟩

public lemma local_chart (v : u ≠ 0) (p : 0 < d)
    (q : dist (w/u) o ≤ d) :
    MapsTo (fun z ↦ u*Target o d z) (ball (0:ℂ) 1) (ball w (‖u‖*(2*d))) := by
  intro z m
  have h := norm_pos_iff.mpr v
  rw [mem_ball,dist_comm,← div_lt_iff₀' h,← Plane.shifted v]
  have e := stretch_target o z 0 p
  rw [target_base,dist_zero_right] at e
  linarith only [q,e,dist_triangle_right (w/u) (Target o d z) o,
    mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)]

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
