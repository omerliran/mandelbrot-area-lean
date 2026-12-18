module

public import MandelbrotArea.SampleIntegral
public import MandelbrotArea.QuarticRadial
public import MandelbrotArea.QuarticCombined
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Unweighted radial limits, F(1), and the exceptional area by elementary quadrature
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory Periods LatticeTheta
open LatticeTheta.Quartic (Result direct directF)

@[expose] public def fromResult (b : Result a) (p : 0 < b.dim) := quadrature p b.poly

public theorem read_result (b : Result a) (p : 0 < b.dim) :
    IntegralValue (fromResult b p) a := lattice p b.poly b.pos b.sum

public lemma size_pos (D : ℕ) : 0 < Quartic.size D := by unfold Quartic.size; omega

public lemma dimR : 0 < direct.dim := size_pos _
public lemma dimF : 0 < directF.dim := size_pos _

@[expose] public def radialDensity := fromResult direct dimR
@[expose] public def fDensity := fromResult directF dimF

public theorem radial_value : IntegralValue radialDensity (2*volume.real attracting) :=
  read_result direct dimR

public theorem f_value : IntegralValue fDensity (128*F 1) := read_result directF dimF

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -((∫ t in Ioo (0:ℝ) 1, radialDensity t):ℝ) := by
  rw [Quartic.radial,theta,Quartic.at_quarter.tsum_eq,radial_value.value]

public theorem layers :
    (∑' q, volume.real (layer q)) = (∫ t in Ioo (0:ℝ) 1, radialDensity t)/2 := by
  rw [Quartic.interior,theta,Quartic.at_quarter.tsum_eq,Complex.ofReal_re,radial_value.value]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1)
      (𝓝 ((∫ t in Ioo (0:ℝ) 1, radialDensity t)/2)) := by
  rw [← layers]
  exact lambert_endpoint

public theorem endpoint : F 1 = (∫ t in Ioo (0:ℝ) 1, fDensity t)/128 := by
  rw [f_value.value]
  ring

public theorem area : volume.real M = π*(1-(∫ t in Ioo (0:ℝ) 1, fDensity t)/128) := by
  rw [← endpoint,area_endpoint]

end
end MandelbrotArea.AnalyticSum
