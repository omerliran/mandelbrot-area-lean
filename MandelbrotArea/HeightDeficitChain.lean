module

public import MandelbrotArea.HeightDeficitMean
public import MandelbrotArea.HeightDeficitRatio
public import MandelbrotArea.HeightDeficitPeriod
public import MandelbrotArea.HeightDeficitDisk
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# From the height integral to a uniform lower bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}

public theorem height_compare (d : AnalyticOnNhd ℂ f (band 1))
    (a₀ : ∀ z ∈ band 1, 0 ≤ (f z).im)
    (h₀ : 0 < t) (l : t ≤ 1/2) (b₁ : |u-v| ≤ t/3) :
    (f (hline t u)).im ≤ 4*(f (hline t v)).im := by
  obtain ⟨e,r₀,w₀⟩ := height_parameter h₀ b₁
  let F := fun z : ℂ => hline t v + (t:ℂ)*z
  have b₂ : AnalyticOnNhd ℂ F (ball 0 1) :=
    fun _ _ => analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have m : MapsTo F (ball 0 1) (band 1) := height_disk h₀ l v
  have c := d.comp b₂ m
  let G := fun z => -(Complex.I * f (F z))
  have b₃ : AnalyticOnNhd ℂ G (ball 0 1) :=
    fun z j => (analyticAt_const.mul (c z j)).neg
  have g (z : ℂ) : (G z).re = (f (F z)).im := by simp [G]
  have b₄ : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ (G z).re := by
    intro z j
    rw [g]
    exact a₀ _ (height_disk h₀ l v j)
  have j := nonneg_harnack b₃ b₄ r₀
  rw [g,g,show F e = hline t u from w₀,show F 0 = hline t v by simp [F]] at j
  exact j

/-- Compare the mean with the height at any prescribed point by a
uniform number of steps, using periodicity to stay within one period. -/
public theorem StripShift.uniform_mean (d : StripShift f 1 p q)
    (a₀ : ∀ z ∈ band 1, 0 ≤ (f z).im)
    (h₀ : 0 < t) (l : t ≤ 1/2) (b₁ : p ≤ N * (t/3)) (v : ℝ) :
    t*q ≤ p*(4^N*(f (hline t v)).im) := by
  have m : t ∈ Ioo 0 1 := ⟨h₀,l.trans_lt (half_lt_self one_pos)⟩
  refine (d.mean_lower a₀ m).trans (d.le_integral m ?_)
  intro u
  obtain ⟨s,a,b⟩ := d.close_height m u v
  change (f (hline t u)).im ≤ _
  rw [b]
  exact height_chain (g := fun y => (f (hline t y)).im) h₀
    (fun _ _ y => height_compare d.reg a₀ h₀ l y) (a.trans b₁)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
