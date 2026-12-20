module

public import MandelbrotArea.RimReturnPlaneBridgeNeedle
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A uniform enclosure for the image of the logarithmic chart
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

public lemma rectangular (d : 0 ≤ δ) (a : -δ ≤ z.re) (b : z.re ≤ 1+δ)
    (m : |z.im| ≤ ε) : z ∈ cthickening (δ+ε) unitInterval := by
  let t := max 0 (min 1 z.re)
  have T : t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have J : |z.re-t| ≤ δ := by
    unfold t
    rcases le_total z.re 0 with u|u
    · rw [min_eq_right (u.trans zero_le_one),max_eq_left u,sub_zero,abs_of_nonpos u]
      linarith only [a]
    rcases le_total z.re 1 with v|v
    · rw [min_eq_right v,max_eq_right u,sub_self,abs_zero]
      exact d
    rw [min_eq_left v,max_eq_right zero_le_one,abs_of_nonneg (sub_nonneg.mpr v)]
    linarith only [b]
  apply mem_cthickening_of_dist_le z (t:ℂ) (δ+ε) unitInterval ⟨t,T,rfl⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact add_le_add J m

public theorem thin (p : 0 < M) (a : 0 < ρ) (w : ρ = 1-Real.exp (-(M+1))) :
    MapsTo (needle M ρ) Renorm.disk (cthickening (1/M+Real.pi/M) unitInterval) := by
  intro z m
  have l : ‖(ρ:ℂ)*z‖ ≤ ρ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact mul_le_of_le_one_right a.le (mem_ball_zero_iff.mp m).le
  have v : ρ < 1 := by linarith only [w,Real.exp_pos (-(M+1))]
  have u : Real.exp (-(M+1)) ≤ ‖1-(ρ:ℂ)*z‖ := by
    have t := norm_sub_norm_le (1:ℂ) ((ρ:ℂ)*z)
    rw [norm_one] at t
    linarith only [t,l,w]
  have t := Real.log_le_log (Real.exp_pos _) u
  rw [Real.log_exp] at t
  have r : Real.log ‖1-(ρ:ℂ)*z‖ ≤ 1 := by
    have J := norm_sub_le (1:ℂ) ((ρ:ℂ)*z)
    rw [norm_one] at J
    linarith only [J,l,v,Real.log_le_sub_one_of_pos ((Real.exp_pos _).trans_le u)]
  apply rectangular (by positivity)
  · rw [needle,Complex.div_ofReal_re,Complex.neg_re,Complex.log_re,← neg_div,
      div_le_div_iff_of_pos_right p]
    exact neg_le_neg r
  · rw [needle,Complex.div_ofReal_re,Complex.neg_re,Complex.log_re,div_le_iff₀ p,
      add_mul,div_mul_cancel₀ _ p.ne']
    linarith only [t]
  · rw [needle,Complex.div_ofReal_im,Complex.neg_im,Complex.log_im,abs_div,abs_neg,
      abs_of_pos p,div_le_div_iff_of_pos_right p]
    exact Complex.abs_arg_le_pi _

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
