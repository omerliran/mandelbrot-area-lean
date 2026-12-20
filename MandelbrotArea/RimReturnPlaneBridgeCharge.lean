module

public import MandelbrotArea.RimReturnPlaneBridgeSections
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
# A bounded test point visit forces a strong critical visit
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

public lemma marker_bounds (w : Marker c k n G p v K) :
    stretch ‖p‖ ≤ (2*K)^2 ∧ ‖deriv G p‖ ≤ 2*K^4 := by
  have H := w.inside
  have P := w.family.pos
  have J := sub_pos.mpr H
  constructor
  · unfold stretch
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ J]
    linarith only [H,w.guard]
  · refine (derivative_upper w.family.analytic w.family.injective H).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have D := pow_le_pow_left₀ zero_le_one w.guard 3
    have E := mul_le_mul w.family.upper (show 1+‖p‖ ≤ 2 by linarith) (by positivity) P.le
    linarith only [E,mul_le_mul_of_nonneg_left D P.le]

/-- A visit separated from the prefix forces a strong visit of the
prefix itself at the preceding time. -/
public lemma charge (s : InfiniteReturns c) (w : Marker c k n G p v K) (g : j < n)
    (u : ‖sectionAt c k j G 0‖ ≤ R * ‖critical k c‖)
    (D : δ*‖critical k c‖ ≤ dist (sectionAt c k j G 0) (critical j c)) :
    ‖critical j c‖ ≤ (2*K)^2*R*‖critical k c‖ ∧ δ/(2*K^5) ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨H,h,a,b⟩ := slice s w g
  obtain ⟨E,F⟩ := marker_bounds w
  have z := norm_pos_iff.mpr (s.no_center k)
  have r := w.family.pos
  constructor
  · have e := H.outside h w.inside
    rw [a,dist_zero_right,dist_zero_right] at e
    rw [mul_assoc]
    exact e.trans (mul_le_mul E u (norm_nonneg _) (sq_nonneg _))
  have e := (reverse_growth H.ana H.inj w.inside).1
  rw [a,b,← dist_eq_norm,norm_mul,norm_mul,norm_pow] at e
  have f := mul_le_mul_of_nonneg_right w.guard
    (dist_nonneg (x := sectionAt c k j G 0) (y := critical j c))
  have i : δ*‖critical k c‖ ≤ 4*K^5*‖dyn c j‖*‖critical k c‖^2 := by
    have m := mul_le_mul_of_nonneg_left F
      (show 0 ≤ K*‖dyn c j‖*‖critical k c‖^2 by positivity)
    linarith only [D,f,m,mul_le_mul_of_nonneg_left e r.le]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
  have y : ‖critical k c‖ ≤ ‖critical j c‖ :=
    (le_mul_of_one_le_right z.le w.scale).trans (w.first j g)
  apply le_of_mul_le_mul_right _ z
  linarith only [i,mul_le_mul_of_nonneg_right y
    (show 0 ≤ K^5*‖dyn c j‖*‖critical k c‖ by positivity)]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
