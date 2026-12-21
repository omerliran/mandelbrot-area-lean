module

public import MandelbrotArea.RadialSumPackedRecover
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
# The disk annihilates every off-diagonal moment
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

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

@[expose] public def basis (i j : ℕ) (z : ℂ) := z^i*conj z^j

public lemma continuous_basis (i j : ℕ) : Continuous (basis i j) := by
  unfold basis
  fun_prop

public lemma rotates (h : ‖w‖ = 1) (f : ℂ → ℂ) :
    (∫ z in ball (0:ℂ) 1, f z) = ∫ z in ball (0:ℂ) 1, f (w*z) := by
  let r : ℂ → ℂ := fun z ↦ w*z
  have q : w ≠ 0 := norm_ne_zero_iff.mp (by rw [h];norm_num)
  have E : r '' ball (0:ℂ) 1 = ball (0:ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨u,m,rfl⟩
      simpa [mem_ball_zero_iff,r,norm_mul,h] using m
    intro m
    exact ⟨z/w,by simpa [mem_ball_zero_iff,norm_div,h] using m,mul_div_cancel₀ _ q⟩
  have J : InjOn r (ball (0:ℂ) 1) := fun _ _ _ _ e ↦ mul_left_cancel₀ q e
  have H (z : ℂ) : HasDerivAt r w z := by
    have F := (hasDerivAt_id' z).const_mul w
    rw [mul_one] at F
    exact F
  have D (z : ℂ) (_ : z ∈ ball (0:ℂ) 1) :
      HasFDerivWithinAt r (fderiv ℝ r z) (ball 0 1) z :=
    ((H z).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have Y := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball D J f
  simp only [E,Complex.fderiv_det (H _).differentiableAt,(H _).deriv,h,one_pow,abs_one,
    one_smul] at Y
  exact Y

public lemma off_diagonal (b : i ≠ j) :
    (∫ z in ball (0:ℂ) 1, basis i j z) = 0 := by
  let n := i+j+1
  let w := Complex.exp (2*π*Complex.I/(n:ℂ))
  have p : 0 < n := Nat.succ_pos _
  have u : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp _ p.ne'
  have m := u.norm'_eq_one p.ne'
  have e : w * conj w = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m,one_pow,Complex.ofReal_one]
  have v : basis i j w ≠ 1 := by
    intro t
    apply b
    apply u.pow_inj (by unfold n;omega) (by unfold n;omega)
    have r := congrArg (fun z ↦ z*w^j) t
    dsimp only [basis] at r
    rwa [mul_assoc,← mul_pow,mul_comm (conj w),e,one_pow,mul_one,one_mul] at r
  have G (z : ℂ) : basis i j (w*z) = basis i j w * basis i j z := by
    simp only [basis,map_mul,mul_pow]
    ring
  have A := rotates m (basis i j)
  simp_rw [G,integral_const_mul] at A
  exact (mul_eq_zero.mp
    (show (basis i j w - 1)*(∫ z in ball (0:ℂ) 1, basis i j z) = 0 by
      rw [sub_mul,one_mul,← A,sub_self])).resolve_left (sub_ne_zero.mpr v)

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
