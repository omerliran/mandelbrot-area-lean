module

public import MandelbrotArea.RadialSumPackingFoldChord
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
# Simultaneous disjoint disks tangent at all roots of unity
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

/-- The same scale factor is used at every rational angle. -/
public structure Scale (s : ℝ) : Prop where
  pos : 0 < s
  top : s ≤ 4/3

@[expose] public def radius (s : ℝ) (v : Turn) := s * discount 2 v
@[expose] public def center (s : ℝ) (v : Turn) := ((1-radius s v:ℝ):ℂ)*v.val
@[expose] public def disk (s : ℝ) (v : Turn) := ball (center s v) (radius s v)

public lemma radius_pos (a : Scale s) (v : Turn) : 0 < radius s v := by
  have p := turn_order_pos v
  have t := a.pos
  unfold radius discount
  positivity

public lemma radius_small (a : Scale s) (v : Turn) : radius s v ≤ 1/3 := by
  have p := turn_order_pos v
  have t := pow_le_pow_left₀ (by norm_num) (turn_order_ge_two v) 2
  unfold radius discount
  field_simp
  linarith only [t,a.top]

public lemma eq_dist (a : Scale s) (v v' : Turn) :
    dist (center s v) (center s v')^2 =
      (radius s v - radius s v')^2 +
      (1-radius s v)*(1-radius s v')*‖v.val-v'.val‖^2 := by
  have p : 0 ≤ 1-radius s v := by linarith only [radius_small a v]
  have q : 0 ≤ 1-radius s v' := by linarith only [radius_small a v']
  rw [dist_eq_norm,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    center,center,norm_mul,norm_mul,unit_norm,unit_norm,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg p,Real.norm_of_nonneg q,map_mul,
    Complex.conj_ofReal]
  rw [show (((1-radius s v:ℝ):ℂ)*v.val) *
      (((1-radius s v':ℝ):ℂ)*conj v'.val) =
        ((1-radius s v:ℝ):ℂ)*(((1-radius s v':ℝ):ℂ)*(v.val*conj v'.val)) by ring,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

public lemma separated (a : Scale s) (h : v ≠ v') :
    4*radius s v*radius s v' ≤ (1-radius s v)*(1-radius s v')*‖v.val-v'.val‖^2 := by
  have b : 2/3 ≤ 1-radius s v := by linarith only [radius_small a v]
  have c : 2/3 ≤ 1-radius s v' := by linarith only [radius_small a v']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul b c (by norm_num) (by linarith only [b])) (sq_nonneg _))
  have p := turn_order_pos v
  have q := turn_order_pos v'
  have C := pow_le_pow_left₀ (by norm_num) (chord h) 2
  have D := pow_le_pow_left₀ a.pos.le a.top 2
  unfold radius discount
  field_simp
  linarith only [C,D]

public theorem disjoint (a : Scale s) : Pairwise (Disjoint on disk s) := by
  intro v v' h
  apply (disjoint_ball_ball_iff (radius_pos a v) (radius_pos a v')).mpr
  apply le_of_sq_le_sq _ dist_nonneg
  rw [eq_dist a]
  linarith only [separated a h]

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
