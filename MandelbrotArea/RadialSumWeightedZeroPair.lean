module

public import MandelbrotArea.RadialSumWeightedZeroValues
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Two real, simple roots and the linear numerator obstruction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
namespace Zeros

public structure Pair (x y : ℝ) : Prop where
  left : x ∈ Ioo (-1 : ℝ) 0
  right : y ∈ Ioo (0 : ℝ) 1
  all : ∀ z : ℂ, ‖z‖ ≤ 1 → (F z = 0 ↔ z = x ∨ z = y)
  negative : deriv F x ≠ 0
  positive : deriv F y ≠ 0

public theorem disk (h : t ∈ Ioo (-1 : ℝ) 1) : ‖(t : ℂ)‖ < 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact h

public theorem pair_of_signs (v : volume.real attracting ≤ 1.50714139)
    {l r s t : ℝ} (hl : -1 ≤ l) (hr : r ≤ 0) (hs : 0 ≤ s) (ht : t ≤ 1)
    (a : l ≤ r) (b : s ≤ t) (c : value C l < 0) (d : 0 < value C r)
    (e : 0 < value C s) (f : value C t < 0) :
    ∃ x ∈ Ioo l r, ∃ y ∈ Ioo s t, Pair x y := by
  have w := continuous corrections.summable
  obtain ⟨x,X,A⟩ := intermediate_value_Ioo a
    (w.mono (Icc_subset_Icc hl (hr.trans zero_le_one))) (show 0 ∈ _ from ⟨c,d⟩)
  obtain ⟨y,Y,B⟩ := intermediate_value_Ioo' b
    (w.mono (Icc_subset_Icc ((by norm_num : (-1 : ℝ) ≤ 0).trans hs) ht))
    (show 0 ∈ _ from ⟨f,e⟩)
  have i := hl.trans_lt X.1
  have j := X.2.trans_le hr
  have m := hs.trans_lt Y.1
  have n := Y.2.trans_le ht
  have p := disk (t:=x) ⟨i,j.trans zero_lt_one⟩
  have q := disk (t:=y) ⟨(by norm_num : (-1 : ℝ) < 0).trans m,n⟩
  have g : root x := ⟨p.le,by rw [real_eq,A,Complex.ofReal_zero]⟩
  have u : root y := ⟨q.le,by rw [real_eq,B,Complex.ofReal_zero]⟩
  have D : (x : ℂ) ≠ y := by exact_mod_cast (j.trans m).ne
  refine ⟨x,X,y,Y,⟨i,j⟩,⟨m,n⟩,?_,simple v g p u D,simple v u q g D.symm⟩
  intro z hz
  refine ⟨fun H ↦ at_most_two v g u D ⟨hz,H⟩,?_⟩
  rintro (rfl|rfl)
  · exact g.2
  exact u.2

public theorem two_simple (v : volume.real attracting ≤ 1.50714139) :
    ∃ x y : ℝ, Pair x y := by
  have h : (-1 : ℝ) ≤ 0 := by norm_num
  obtain ⟨x,_,y,_,d⟩ := pair_of_signs v (le_refl (-1)) le_rfl le_rfl (le_refl 1)
    h zero_le_one (ends v ⟨le_rfl,by norm_num⟩ (by norm_num)) center center
    (ends v ⟨by norm_num,le_rfl⟩ (by norm_num))
  exact ⟨x,y,d⟩

public theorem no_linear (v : volume.real attracting ≤ 1.50714139)
    {D : ℝ → ℝ} (h : D 0 ≠ 0) :
    ¬ ∀ t ∈ Ioo (-1 : ℝ) 1, D t*value C t = α+t*β := by
  intro g
  obtain ⟨x,y,d⟩ := two_simple v
  have X : x ∈ Ioo (-1 : ℝ) 1 := ⟨d.left.1,d.left.2.trans zero_lt_one⟩
  have Y : y ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans d.right.1,d.right.2⟩
  have a := (d.all _ (disk X).le).mpr (Or.inl rfl)
  have b := (d.all _ (disk Y).le).mpr (Or.inr rfl)
  rw [real_eq,Complex.ofReal_eq_zero] at a b
  have i := g x X
  have j := g y Y
  rw [a,mul_zero] at i
  rw [b,mul_zero] at j
  have eq : β = 0 :=
    (mul_eq_zero.mp (show (x-y)*β = 0 by linarith only [i,j])).resolve_left
      (sub_ne_zero.mpr (d.left.2.trans d.right.1).ne)
  have t := g 0 (by constructor <;> norm_num)
  rw [eq,mul_zero,add_zero] at i t
  exact mul_ne_zero h center.ne' (t.trans i.symm)

end Zeros

end Weighted

end
end MandelbrotArea.Periods.RadialSum
