module

public import MandelbrotArea.AnnulusTurnLevel
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A logarithm of the loop in the outer coordinate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U K : Set ℂ}
  {f g F P C : ℂ → ℂ} {h s t p r : ℝ} {x y z : ℂ}
  {γ β : I → ℂ} {H : I × I → ℂ}

/-- Express the physical collar as an exponential loop inside the open
leg chart. Its logarithmic displacement is single valued over the lap. -/
public theorem Layout.collar_log (S : Layout Idx) (i : Idx) (b : DiskMap g U)
    (m : S.island i ⊆ U) (e : S.chart i 0 = g 0) :
    ∃ (t : ℝ) (A : I → ℂ), t ∈ Ioo 0 (S.height i) ∧ Continuous A ∧
      (∀ u, (A u).re < 0) ∧ A 1 = A 0 ∧
      ∀ u : I, g (wind (u:ℝ) * Complex.exp (A u)) = lap (S.chart i ∘ wind) t u := by
  obtain ⟨r,l,B,c,z⟩ := chart_log (S.closedChart i) b m e
  have pos := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨t,u,v⟩ := exists_between (lt_min (S.collars.port i).thick
    (div_pos (Real.log_pos l) pos))
  have j := lt_min_iff.mp v
  let ρ := Real.exp (2*π*t)
  have lr : ρ < r :=
    (Real.exp_lt_exp.mpr (by rw [mul_comm]; exact (lt_div_iff₀ pos).mp j.2)).trans_eq
      (Real.exp_log (zero_lt_one.trans l))
  let W : I → ℂ := fun y => (ρ:ℂ) * wind (y:ℝ)
  have h (y : I) : W y ∈ ball 0 r := by
    unfold W
    rw [mem_ball_zero_iff,norm_mul,turn_wind,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact lr
  let A : I → ℂ := fun y => ((2*π*t:ℝ):ℂ) + B (W y)
  have k (y : I) : wind (y:ℝ) * Complex.exp (A y) = W y * Complex.exp (B (W y)) := by
    unfold A
    rw [Complex.exp_add,← Complex.ofReal_exp,← mul_assoc,mul_comm (wind _)]
  refine ⟨t,A,⟨u,j.1⟩,continuous_const.add
    (c.comp_continuous (f := W) (continuous_const.mul turn_cont) h),?_,?_,?_⟩
  · intro y
    have l₀ := mem_ball_zero_iff.mp (z _ (h y)).1
    rw [← k y,norm_mul,turn_wind,one_mul,Complex.norm_exp,Real.exp_lt_one_iff] at l₀
    exact l₀
  · unfold A W
    rw [turn_closed]
  intro y
  rw [k y,collar_lap]
  exact (z _ (h y)).2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
