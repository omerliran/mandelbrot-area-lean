module

public import MandelbrotArea.RadialSumPackingFoldRadius
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

import Mathlib.Analysis.Complex.Poisson
/-!
# Affine maps onto tangent subdisks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

/-- Map the open disk onto the tangent subdisk. -/
@[expose] public def insert (s : ℝ) (v : Turn) (z : ℂ) :=
  center s v + (radius s v:ℂ)*v.val*z

public lemma at_one (s : ℝ) (v : Turn) : insert s v 1 = v.val := by
  rw [insert,center,Complex.ofReal_sub,Complex.ofReal_one]
  ring

public lemma insertion (s : ℝ) (v : Turn) (z : ℂ) :
    HasDerivAt (insert s v) ((radius s v:ℂ)*v.val) z := by
  have h := (((hasDerivAt_id' z).const_mul ((radius s v:ℂ)*v.val)).const_add (center s v))
  rw [mul_one] at h
  exact h

public lemma entire (s : ℝ) (v : Turn) (z : ℂ) : AnalyticAt ℂ (insert s v) z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

public lemma slope_norm (a : Scale s) (v : Turn) :
    ‖(radius s v:ℂ)*v.val‖ = radius s v := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (radius_pos a v).le,unit_norm,mul_one]

public lemma injective (a : Scale s) (v : Turn) : Injective (insert s v) := by
  have p := norm_pos_iff.mp ((radius_pos a v).trans_eq (slope_norm a v).symm)
  exact fun _ _ h ↦ mul_left_cancel₀ p (add_left_cancel h)

public lemma image (a : Scale s) (v : Turn) :
    insert s v '' ball 0 1 = disk s v := by
  have p := radius_pos a v
  have q := norm_pos_iff.mp (p.trans_eq (slope_norm a v).symm)
  ext z
  constructor
  · rintro ⟨u,m,rfl⟩
    rw [disk,mem_ball,insert,dist_eq_norm,add_sub_cancel_left,norm_mul,slope_norm a]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp m) p
  intro m
  refine ⟨(z-center s v)/((radius s v:ℂ)*v.val),?_,?_⟩
  · rw [mem_ball_zero_iff,norm_div,slope_norm a,div_lt_iff₀ p,one_mul,← dist_eq_norm]
    exact m
  rw [insert,mul_div_cancel₀ _ q,add_sub_cancel]

public lemma inside (a : Scale s) (v : Turn) : disk s v ⊆ ball (0:ℂ) 1 := by
  have p : 0 ≤ 1-radius s v := by linarith only [radius_small a v]
  have q : ‖center s v‖ = 1-radius s v := by
    rw [center,norm_mul,Complex.norm_real,Real.norm_of_nonneg p,unit_norm,mul_one]
  intro z m
  have n := mem_ball.mp m
  rw [dist_eq_norm] at n
  rw [mem_ball_zero_iff]
  linarith only [n,q,norm_sub_norm_le z (center s v)]

public lemma maps (a : Scale s) (v : Turn) : MapsTo (insert s v) (ball 0 1) (ball 0 1) :=
  fun _ m ↦ inside a v ((image a v).subset (mem_image_of_mem _ m))

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
