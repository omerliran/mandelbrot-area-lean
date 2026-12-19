module

public import MandelbrotArea.RimReturnPlaneExchangeValues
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
# Comparing the excess from a boundary strip with the observed masses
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
@[expose] public def core (x : ℂ) (h₀ : ℝ) := ball x ((1-1/10^16)*h₀)
@[expose] public def safe (x : ℂ) (h₀ : ℝ) := ball x ((1-2/10^16)*h₀)
@[expose] public def strip (x : ℂ) (h₀ : ℝ) := ball x h₀ \ safe x h₀

public lemma core_sub (p : 0 < h₀) : core x h₀ ⊆ ball x h₀ :=
  ball_subset_ball (by linarith only [p])

public lemma strip_small (p : 0 < h₀) : ball x (3*h₀/4) ⊆ core x h₀ :=
  ball_subset_ball (by linarith only [p])

public lemma area (x : ℂ) (p : 0 < r) : volume.real (ball x r) = r^2*π := by
  rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal p.le,ENNReal.coe_toReal]
  rfl

public lemma spot_area (x : ℂ) (p : 0 < h₀) :
    volume.real (spot x h₀) = (h₀/10000)^2*π :=
  area x (by positivity)

public lemma strip_area (x : ℂ) (p : 0 < h₀) :
    1000000*volume.real (strip x h₀) ≤ volume.real (spot x h₀) := by
  have a : safe x h₀ ⊆ ball x h₀ := ball_subset_ball (by linarith only [p])
  rw [strip,measureReal_sdiff a measurableSet_ball measure_ball_lt_top.ne,area x p,
    safe,area x (show 0 < (1-2/10^16)*h₀ by linarith only [p]),spot_area x p]
  linarith only [mul_nonneg (sq_nonneg h₀) Real.pi_pos.le]

namespace Peak
variable (H₁ : Peak F o x R h₀)
include H₁

public lemma centre_sub : spot x h₀ ⊆ ball x (3*h₀/4) :=
  spot_subset H₁.pos (by rw [dist_self];linarith only [H₁.pos])

public lemma high_mass (i : IntegrableOn F (ball x h₀)) :
    9999*(volume.real (spot x h₀)*‖F x‖) ≤ 10000*(∫ z in spot x h₀, ‖F z‖) := by
  have a := setIntegral_mono_on (integrableOn_const measure_ball_ne_top)
    ((i.mono_set (H₁.centre_sub.trans ((strip_small H₁.pos).trans
      (core_sub H₁.pos)))).norm.const_mul 10000)
    measurableSet_ball (fun _ h ↦ H₁.larger h)
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at a
  unfold spot at *
  linarith only [a]

public lemma low_mass (i : IntegrableOn F (ball x h₀))
    (d : dist y o + h₀/2 = dist x o) (t : dist y x ≤ h₀/2) :
    10000*(∫ z in spot y h₀, ‖F z‖) ≤ 9993*(volume.real (spot x h₀)*‖F x‖) := by
  have a := setIntegral_mono_on ((i.mono_set ((spot_subset H₁.pos t).trans
    ((strip_small H₁.pos).trans (core_sub H₁.pos)))).norm.const_mul 10000)
    (integrableOn_const measure_ball_ne_top) measurableSet_ball (fun _ h ↦ H₁.smaller d h)
  rw [integral_const_mul,setIntegral_const,smul_eq_mul] at a
  have j : volume.real (spot y h₀) = volume.real (spot x h₀) := by
    rw [spot_area y H₁.pos,spot_area x H₁.pos]
  rw [← j]
  unfold spot at *
  linarith only [a]

public lemma strip_mass (i : IntegrableOn F (ball x h₀)) :
    1000000*(∫ z in strip x h₀, ‖F z‖) ≤ 4*(volume.real (spot x h₀)*‖F x‖) := by
  have y : volume (strip x h₀) ≠ ⊤ :=
    measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have a := setIntegral_mono_on (i.mono_set sdiff_subset).norm (integrableOn_const y)
    (measurableSet_ball.diff measurableSet_ball)
    (fun z m ↦ H₁.upper (z:=z) (by linarith only [H₁.pos,mem_ball.mp m.1]))
  rw [setIntegral_const,smul_eq_mul] at a
  have j := mul_le_mul_of_nonneg_right (strip_area x H₁.pos) (norm_nonneg (F x))
  unfold strip safe at *
  linarith only [a,j]

end Peak

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
