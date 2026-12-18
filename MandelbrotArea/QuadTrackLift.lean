module

public import MandelbrotArea.QuadTrackSpeed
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
# Continuation of the rescaled critical value on a fixed disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
public lemma improve (p : Scale c n ‖critical n c‖ A)
    (q : Data c n ρ η K (η*(1-ρ)/4)) (w : 0 < η) (k : η ≤ 1/2)
    (v : ρ < 1) (u : 0 < r) (j : r ≤ ρ)
    (h : Disk (change c n) c r g (box c n η)) :
    MapsTo g (ball 0 r) (frame c n ρ (η/2)) := by
  have t (z : ℂ) (m : z ∈ ball (0:ℂ) r) : ‖change c n (g z)‖ ≤ ρ :=
    by rw [h.right z m]; exact (mem_ball_zero_iff.mp m).le.trans j
  have a (z : ℂ) (m : z ∈ ball (0:ℂ) r) := q.scale _ (t _ m)
  intro z m
  refine ⟨t _ m,?_⟩
  intro i l
  have e {x : ℂ} (m : x ∈ ball (0:ℂ) r) := speed p q w k v j h l m
  apply max_le
  · have b := variation (B:=η/2*stretch c n i) (F:=critical i / critical n) u (j.trans v.le) h.analytic
      (fun x y ↦ ((critical_entire i).analyticAt _).div
        ((critical_entire n).analyticAt _) (a x y).nz)
      (fun x y ↦ div_ne_zero (state_regular (a x y) l.le) (a x y).nz)
      (fun x y ↦ by rw [ratio_deriv (a x y) l]; exact (e y).2) m
    simpa only [Pi.div_apply,norm_div,h.origin,stretch] using b
  · have b := variation (B:=η/2*stretch c n i) (F:=model i) u (j.trans v.le) h.analytic
      (fun _ _ ↦ model_analytic _ _) (fun x y ↦ state_ne (a x y) l.le)
      (fun _ y ↦ (e y).1) m
    rwa [h.origin] at b

public theorem inverse (p : Scale c n ‖critical n c‖ A)
    (q : Data c n ρ η K (η*(1-ρ)/4)) (w : 0 < η) (k : η ≤ 1/2)
    (t : 0 < ρ) (v : ρ < 1) :
    ∃ g : ℂ → ℂ, Disk (change c n) c ρ g (box c n η) := by
  have d (i) (l : i < n) : 0 < stretch c n i := by linarith only [q.depth i l]
  have s := compact q.time (by linarith only [k] : η/2 ≤ 1/2) q.scale q.depth
  refine extend t (change_zero p) (origin p d (half_pos w) t) (analytic _ _) s
    (fun a m ↦ inner (q.scale _ m.1) d w m.2) ?_ (fun u j h ↦ improve p q w k v u j h)
  rintro a ⟨b,y⟩
  have e : a ∈ frame c n ρ η := ⟨b,mem_of_mem_nhds (inner (q.scale _ b) d w y)⟩
  rw [change_deriv]
  exact div_ne_zero (q.bounds _ e).regular (state_ne p le_rfl)

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
