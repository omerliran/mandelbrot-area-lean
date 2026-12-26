module

public import MandelbrotArea.AnnulusTurnRing

/-!
# The round annulus stays outside the prescribed closed disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U K : Set ℂ} {g : ℂ → ℂ} {R s : ℝ}

public theorem ring_level (a : 0 < R) (b : R < 1) (v : s ∈ Ioo 0 (annularHeight R)) :
    R < R*Real.exp (2*π*s) ∧ R*Real.exp (2*π*s) < 1 := by
  have p := mul_pos zero_lt_two Real.pi_pos
  have u := mul_lt_mul_of_pos_left v.2 p
  rw [annularHeight,mul_div_cancel₀ _ p.ne'] at u
  have q := (Real.lt_log_iff_exp_lt (zero_lt_one.trans ((one_lt_div a).mpr b))).mp u
  exact ⟨lt_mul_of_one_lt_right a (Real.one_lt_exp_iff.mpr (mul_pos p v.1)),
    (mul_comm _ _).trans_lt ((lt_div_iff₀ a).mp q)⟩

public theorem ring_data (d : DiskMap g U) (a : 0 < R) (b : R < 1)
    (k : K ⊆ g '' closedBall 0 R) :
    AnalyticOnNhd ℂ (ringMap g R) (band (annularHeight R)) ∧
    MapsTo (ringMap g R) (band (annularHeight R)) (U \ K) ∧
    ∀ z ∈ band (annularHeight R), ringMap g R (z+1) = ringMap g R z := by
  have levels (z : ℂ) (m : z ∈ band (annularHeight R)) :
      R < ‖(R:ℂ) * wind z‖ ∧ ‖(R:ℂ) * wind z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le,wind_norm]
    exact ring_level a b m
  have inside (z : ℂ) (m : z ∈ band (annularHeight R)) : (R:ℂ) * wind z ∈ disk :=
    mem_ball_zero_iff.mpr (levels z m).2
  refine ⟨?_,?_,?_⟩
  · intro z m
    exact (d.analytic _ (inside z m)).comp (f := fun y => (R:ℂ) * wind y)
      (analyticAt_const.mul (wind_reg z))
  · intro z m
    refine ⟨d.bij.mapsTo (inside z m),?_⟩
    intro h
    obtain ⟨w,t,e⟩ := k h
    have eq := d.bij.injOn (closedBall_subset_ball b t) (inside z m) e
    exact (levels z m).1.not_ge (eq ▸ mem_closedBall_zero_iff.mp t)
  · intro z _
    have e : wind (z+1) = wind z := by simpa using wind_add z 1
    rw [ringMap,ringMap,e]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
