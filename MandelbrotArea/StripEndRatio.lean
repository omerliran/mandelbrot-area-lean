module

public import MandelbrotArea.StripEndRange
public import MandelbrotArea.StripEndChain
public import MandelbrotArea.StripEndMax
public import MandelbrotArea.StripEndKoebe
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
# Comparing distances on an entire horizontal level
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {i : Idx} {U V K L D : Set ℂ}
  {f g C : ℂ → ℂ} {h s t p r a b : ℝ} {x y z : ℂ} {N : ℕ}

/-- The images of any two points of the level have comparable
distance to a value omitted on every test disk along that level. -/
public theorem StripEnd.level_ratio (d : StripEnd f K p)
    (v : 0 < r) (u : 2*r ≤ p) (a : r ≤ t) (b : t+r ≤ 1/2)
    (w : 3*p ≤ N*r) (e : ∀ x : ℝ, y ∉ f '' ball (hline t x) r) :
    ∀ x ∈ stripLevel f t, ∀ z ∈ stripLevel f t, dist x y ≤ 4^N * dist z y := by
  have t₀ := v.trans_le a
  have t₁ : t < 1 := by linarith
  let g : ℝ → ℝ := fun x => dist (f (hline t x)) y
  have j (x z : ℝ) (l : |x-z| ≤ r/3) : g x ≤ 4*g z := by
    have l₀ : r ≤ (hline t z).im := by rwa [hline_im]
    have l₁ : (hline t z).im+r ≤ 1/2 := by rwa [hline_im]
    have sub := (StripEnd.ball_low l₀ l₁).trans (band_thin (by norm_num : (1:ℝ)/2 ≤ 1))
    exact ball_distortion v (d.reg.mono sub) (d.small_inj u l₀ l₁)
      (e z) ((hline_dist t x z).trans_le l)
  intro x m z n
  obtain ⟨i,h,rfl⟩ := d.level_rep t₀ t₁ m
  obtain ⟨k,s,rfl⟩ := d.level_rep t₀ t₁ n
  exact height_chain (N := N) v j (a := i) (b := k)
    (abs_le.mpr ⟨by linarith [h.1,s.2],by linarith [h.2,s.1]⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
