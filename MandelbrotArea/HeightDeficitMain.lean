module

public import MandelbrotArea.HeightDeficitChain
public import MandelbrotArea.HeightDeficitBarrier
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
# The height deficit for a double period and a bound for intermediate images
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

/-- When the target period is at most half the source period, the
height drops by a uniform fraction over all points of a low band
whose aspect ratio is bounded below. -/
public theorem LowShift.deficit (d : LowShift f p q) (e₀ : 2*q ≤ p)
    (l : h ≤ 1/2) (b₁ : p ≤ N*(h/6))
    (a : 0 < z.im) (b : z.im ≤ h) :
    (f z).im ≤ (1-clearance N)*h := by
  have y := b.trans l
  have m : z ∈ band 1 := ⟨a,y.trans_lt (half_lt_self one_pos)⟩
  have k := d.le m
  have h₀ := a.trans_le b
  have y₀ : 0 ≤ 1-clearance N := by linarith [clearance_half N]
  rcases le_total z.im (h/2) with u|u
  · exact k.trans (u.trans (by nlinarith [clearance_half N]))
  have r : p ≤ N * (z.im/3) :=
    b₁.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have t := d.difference.uniform_mean
    (fun w j => by rw [Complex.sub_im]; exact sub_nonneg.mpr (d.le j)) a y r z.re
  rw [show hline z.im z.re = z by apply Complex.ext <;> simp,Complex.sub_im] at t
  have v : z.im ≤ 2*4^N*(z.im - (f z).im) := by
    apply le_of_mul_le_mul_left _ d.shift.pos
    linarith only [t,mul_le_mul_of_nonneg_left e₀ a.le]
  have b₂ : clearance N * z.im ≤ z.im - (f z).im := by
    rw [clearance,one_div,inv_mul_le_iff₀ (by positivity)]
    exact v
  exact le_trans (show (f z).im ≤ (1-clearance N)*z.im by linarith only [b₂])
    (mul_le_mul_of_nonneg_left b y₀)

/-- Without controlling the period ratio, a strip approaching a
specified island still lies in its ordinary pool at each low height. -/
public theorem Approaches.in_pool (d : Approaches f (S.island i))
    (c : AnalyticOnNhd ℂ f (band 1)) (a : MapsTo f (band 1) S.region)
    (e₀ : 0 < p) (l : ∀ z ∈ band 1, f (z+p) = f z)
    (t₀ : t ≤ 1) : MapsTo f (band t) (S.pool i t) := by
  obtain ⟨g,_,_,b,r,e,w⟩ := d.period_lift one_pos c a e₀ l
  have u : LowShift g p _ := ⟨b,r,w⟩
  intro z j
  have v := band_thin t₀ j
  exact .inr ⟨g z,⟨(r v).1,(u.le v).trans_lt j.2⟩,e z v⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
