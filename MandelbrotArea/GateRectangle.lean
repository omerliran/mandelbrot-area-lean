module

public import MandelbrotArea.Count
public import Ray.Multibrot.CuspArea
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A rectangular family of slow escapes

Over an interval of real parts of length proportional to s², the cusp
estimate permits a vertical strip of width proportional to s³.
This gives area of order s⁵ for a delay of order 1/s.
-/

open Filter Set Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Grid
noncomputable section


@[expose] public def gate (s : ℝ) :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (1/4 + s^2/4) (1/4 + s^2) ×ˢ Ico (-(s^3/80000)) (s^3/80000))

public lemma gate_measurable (s : ℝ) : MeasurableSet (gate s) :=
  Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

variable {s : ℝ} {c : ℂ}

public theorem gate_area (p : 0 < s) : volume.real (gate s) = 3 * s^5 / 160000 := by
  rw [measureReal_def,gate,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by nlinarith [sq_nonneg s]),
    ENNReal.toReal_ofReal (by linarith [pow_pos p 3])]
  ring

public theorem gate_param (p : 0 < s) (u : c ∈ gate s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ s ∧ ∃ h, ‖h‖ ≤ t^3/10000 ∧ c = Cusp.param t h := by
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ :=
    (show c.re ∈ Ico (1/4 + s^2/4) (1/4 + s^2) ∧
      c.im ∈ Ico (-(s^3/80000)) (s^3/80000) from u)
  let t := √(c.re - 1/4)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have t2 : t^2 = c.re - 1/4 := Real.sq_sqrt (by linarith [sq_nonneg s])
  have l : s/2 ≤ t := by nlinarith
  have h : t ≤ s := by nlinarith
  refine ⟨t,by linarith,h,c.im * Complex.I,?_,?_⟩
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have v := pow_le_pow_left₀ (by positivity) l 3
    rw [abs_le]
    constructor <;> linarith
  · apply Complex.ext <;> simp [Cusp.param,t2]

public theorem gate_slow (p : 0 < s) (a : s ≤ 1/4) (u : c ∈ gate s) :
    c ∉ M ∧ ∀ m : ℕ, (m+1:ℝ)*s ≤ 1 → ‖critical m c‖ ≤ 1 := by
  obtain ⟨t,l,b,h,e,rfl⟩ := gate_param p u
  rw [M_eq_multibrot]
  refine ⟨Cusp.param_notMem l (b.trans a) e,fun m hm ↦ ?_⟩
  have z : ((m+1:ℕ):ℝ) * t ≤ 1 := by
    push_cast
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans hm
  have g := Cusp.norm_zc_le_one l (b.trans a) e z
  rw [Cusp.zc_succ_eq_iter] at g
  rw [critical_eq]
  exact g

public theorem gate_square (p : 0 < s) (a : s ≤ 1/4) : gate s ⊆ square := by
  intro z h
  have b : ‖z‖ ≤ 1 := (gate_slow p a h).2 0 (by norm_num; linarith)
  have f {x : ℝ} (hx : |x| ≤ ‖z‖) : x ∈ Ico (-3:ℝ) 3 := by
    obtain ⟨e,g⟩ := abs_le.mp hx
    constructor <;> linarith
  exact ⟨f (Complex.abs_re_le_norm z),f (Complex.abs_im_le_norm z)⟩

end
end MandelbrotArea.Periods.Grid
