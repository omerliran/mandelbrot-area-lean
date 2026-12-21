module

public import MandelbrotArea.RadialSumPackedAffine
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
# A finite contribution including every modeled descendant of the first two periods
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

/-- Every modeled path from the first two components, with the
model at the half turn replaced by the genuine disk. -/
@[expose] public def start : ℂ :=
  (155 * entry (4/3) 0 0 - 149 * (entry (4/3) 0 1 + entry (4/3) 1 0)
    + 143 * entry (4/3) 1 1) / 576

public theorem start_named : Named start := by
  have H := finite_moment scale_four_thirds four_thirds_named
  have G : ∀ k : ℕ, Named (k:ℂ) := named_nat
  have p : Named (155:ℂ) := by simpa using G 155
  have q : Named (149:ℂ) := by simpa using G 149
  have r : Named (143:ℂ) := by simpa using G 143
  have d : Named (576:ℂ) := by simpa using G 576
  exact named_div (named_add (named_sub (named_mul p (H _ _))
    (named_mul q (named_add (H _ _) (H _ _)))) (named_mul r (H _ _))) d (by norm_num)

public theorem start_eq :
    start = ((change (4/3) first + change (4/3) Quadratic.disk:ℝ):ℂ) := by
  have q := scale_four_thirds
  rw [change,change,at_primitive _ first_not_target,sub_zero,
    show prediction (4/3) Quadratic.disk = inherited (4/3) (first,halfTurn) from at_child _ _,
    Complex.ofReal_add,Complex.ofReal_sub,main_value q,second_value q,second_inherited q]
  norm_num [pair,start,map_ofNat]
  ring

@[expose] public def tail (U : ↑components) : ℝ :=
  if 2 < period U then change (4/3) U else 0

public lemma tail_at (U : ↑components) :
    tail U = change (4/3) U - (if U = first then change (4/3) first else 0) -
      (if U = Quadratic.disk then change (4/3) Quadratic.disk else 0) := by
  by_cases h : U = first
  · subst U
    simp [tail,first_period,disk_ne.symm]
  by_cases l : U = Quadratic.disk
  · subst U
    simp [tail,disk_period,disk_ne]
  have p := period_pos U
  have d : period U ≠ 2 := fun y ↦ l (Candidate.Four.two_unique y disk_period)
  have e := mt (@only_first U).mp h
  simp [tail,show 2 < period U by omega,h,l]

public theorem tail_sum :
    HasSum tail (volume.real attracting - (change (4/3) first + change (4/3) Quadratic.disk)) := by
  rw [← sub_sub]
  exact (((changes scale_four_thirds (by norm_num)).sub (hasSum_ite_eq first
    (change (4/3) first))).sub (hasSum_ite_eq Quadratic.disk
      (change (4/3) Quadratic.disk))).congr_fun tail_at

public theorem full :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * (start + ((∑' U, tail U:ℝ):ℂ)) := by
  have y := moment_zero
  simp only [moment,pow_zero,one_mul] at y
  rw [y,start_eq,tail_sum.tsum_eq,← Complex.ofReal_add,add_sub_cancel]

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
