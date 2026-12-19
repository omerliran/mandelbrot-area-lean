module

public import MandelbrotArea.QuadHighProbe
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
# Transfer tests for ratios of orbit positions
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
public theorem probe_ratio (N : ℕ) (g : Chain c n b) (l : i < n)
    (k : Scale c n ‖critical n c‖ K) (a : K ≤ R)
    (h : Contacts.Deep c n (6000*R)) :
    Probe c n i N (velocity c i - velocity c n) R K := by
  have p := k.one.trans a
  have m := regular_point g.regular le_rfl
  obtain ⟨r,y⟩ := chart m (K:=1) le_rfl (weaker h (by linarith only [p]))
  rw [one_mul] at y
  have e := weaker h (show 40 ≤ 6000*R by linarith only [p])
  have d := weaker h (show R ≤ 6000*R by linarith only [p])
  have t := (Ratio.view g l.le d).subtract (Ratio.view g le_rfl d) 1
  simp only [one_mul,sub_zero,div_self m] at t
  have z : 0 ≤ stretch c n i := Real.log_nonneg ((one_le_div (norm_pos_iff.mpr m)).mpr
    (by linarith only [e i l,norm_nonneg (critical n c)]))
  have u : 66*π*stretch c n i ≤ rateCap N*stretch c n i :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by simp) Real.pi_pos.le) z
  refine ⟨_,_,_,_,(Ratio.budget g l.le e l).increase u,t,?_,?_,?_,?_⟩
  · rw [norm_zero]; linarith only [k.one]
  · apply (norm_sub_le _ _).trans
    have j : ‖critical n c/critical i c‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (regular_point g.regular l.le))]
      linarith only [e i l,norm_nonneg (critical n c)]
    rw [norm_one]
    linarith only [k.one,j]
  · have u := norm_sub_le (corrected (critical n c) (velocity c i) (Ratio.part c n i))
      (corrected (critical n c) (velocity c n) (Ratio.part c n n))
    have v := u.trans (add_le_add (Ratio.center g l.le y) (Ratio.center g le_rfl y))
    unfold corrected at *
    convert v.trans (show 8*‖model n c‖ + 8*‖model n c‖ ≤ 448*K by
      linarith only [k.upper,k.one]) using 2
    ring
  have a₀ := weaker h (show 2*R ≤ 6000*R by linarith only [p])
  have Q := (line_fit g y k l.le a₀ N).pair (line_fit g y k le_rfl a₀ N) 1
  simp only [one_mul,norm_one] at Q
  convert Q using 1
  ring

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
