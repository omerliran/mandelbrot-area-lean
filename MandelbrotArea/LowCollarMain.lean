module

public import MandelbrotArea.LowCollarPeriod
public import MandelbrotArea.LowCollarBasis
public import MandelbrotArea.LowCollarSign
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
# A period bound from a strip approaching a physical end
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {K U V : Set ℂ} {i j : Idx} {x y z : ℂ}
  {f g : ℂ → ℂ} {r h t p q ε δ : ℝ}

/-- A periodic strip approaching a physical end lifts with a positive
integer number of turns. No winding-number input is required. -/
public theorem Approaches.period_lift (a : Approaches f (S.island i)) (u : 0 < h)
    (b : AnalyticOnNhd ℂ f (band h)) (m : MapsTo f (band h) S.region)
    (r : 0 < p) (e : ∀ z ∈ band h, f (z+p) = f z) :
    ∃ (g : ℂ → ℂ) (n : ℤ), 0 < n ∧ StripShift g h p (n*S.width i) ∧
      MapsTo g (band h) (band 1) ∧ (∀ z ∈ band h, S.strip i (g z) = f z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo g (band δ) (band ε)) := by
  obtain ⟨g,t,v,o,l⟩ := a.lift u b m
  have j (z : ℂ) (w : z ∈ band h) : S.strip i (g (z+p)) = S.strip i (g z) := by
    rw [o _ ((band_shift _ _ _).mpr w),o _ w,e _ w]
  obtain ⟨δ,y,k⟩ := l (1/2) (by norm_num)
  obtain ⟨x,s⟩ := (band_connected (lt_min u y)).nonempty
  have x₀ := band_thin (min_le_left h δ) s
  have x₁ := band_thin (min_le_right h δ) s
  obtain ⟨n,d⟩ := (S.fibers i (k ((band_shift _ p _).mpr x₁)) (k x₁)).mp (j x x₀)
  have c := S.extend_period i u r t v j x₀ d
  have pos := pos_of_mul_pos_left (c.positive u v l) (S.width_pos i).le
  exact ⟨g,n,by exact_mod_cast pos,c,v,o,l⟩

/-- An analytic periodic strip approaching the indicated physical disk
bounds the target period by its aspect ratio. -/
public theorem Approaches.width (a : Approaches f (S.island i)) (u : 0 < h)
    (b : AnalyticOnNhd ℂ f (band h)) (m : MapsTo f (band h) S.region)
    (r : 0 < p) (e : ∀ z ∈ band h, f (z+p) = f z) :
    h * S.width i ≤ p := by
  obtain ⟨_,n,t,d,v,-⟩ := a.period_lift u b m r e
  have k : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (S.width_pos i).le k)
    u.le).trans (by simpa using d.width u v)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
