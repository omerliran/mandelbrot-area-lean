module

public import MandelbrotArea.ParameterWindowCenter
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Each additional center costs a factor of two at the largest period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Window
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

public theorem local_product (h : 0 < R) (u : 5*R ≤ size n x)
    (S : Finset ↑components) (b : ∀ V ∈ S, dist (mark V) x < R)
    (w : H ∈ S) (t : period H ≤ n)
    (v : ∀ V ∈ S, period V ≤ period H) :
    4*R*jac H * 2^(S.erase H).card ≤ (6:ℝ)^period H := by
  let E := (S.erase H).image mark
  have e : (4*R)*jac H*‖dyn (central H) 0‖ * 2^E.card ≤ (6:ℝ)^period H := by
    apply Distortion.half_product H (by positivity) (period_pos H) E (by positivity)
    · intro z a
      have d : dist z (mark H) = 4*R := mem_sphere.mp a
      exact dyn_bound (x:=x) (n:=n) (by linarith only [dist_triangle z (mark H) x,d,b H w,u]) t
    · intro z a
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨d,k⟩ := Finset.mem_erase.mp hV
      exact ⟨injective.ne d,period V-1,by have := period_pos V;have := v V k;omega,
        (central_hit V).hit⟩
    intro z a
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp a
    change dist (mark V) (mark H) < 4*R/2
    linarith only [dist_triangle_right (mark V) (mark H) x,b H w,b V
      (Finset.mem_of_mem_erase hV)]
  rw [show dyn (central H) 0=1 from rfl,norm_one,mul_one,show E.card = (S.erase H).card
    from Finset.card_image_of_injective _ injective] at e
  exact e
end Window
end
end MandelbrotArea.Periods
