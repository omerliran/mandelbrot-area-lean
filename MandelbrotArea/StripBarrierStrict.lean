module

public import MandelbrotArea.StripBarrierCut
public import MandelbrotArea.StripBarrierMax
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
# A strict bound on the two tails controls the whole strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {f g : ℂ → ℂ} {p q s t u v a b c r : ℝ} {x y z : ℂ} {n : ℤ}
/-- A strict bound on both horizontal tails holds everywhere.
A hypothetical counterexample supplies an actual interior maximum
by periodicity of the imaginary part. -/
public theorem StripShift.barrier (d : StripShift f 1 p q) (l : 0 < s) (u : t < 1)
    (lo : ∀ z ∈ band 1, z.im < s → (f z).im < c)
    (hi : ∀ z ∈ band 1, t < z.im → (f z).im < c) :
    ∀ z ∈ band 1, (f z).im < c := by
  intro z h
  by_contra! e
  have k : z.im ∈ Icc s t :=
    ⟨le_of_not_gt (fun w => (lo z h w).not_ge e),
      le_of_not_gt (fun w => (hi z h w).not_ge e)⟩
  obtain ⟨x,m,g⟩ := d.max_middle l u (k.1.trans k.2)
  have v : x ∈ band 1 := ⟨l.trans_le m.1,m.2.trans_lt u⟩
  have r := e.trans (g z k)
  have max (w : ℂ) (a : w ∈ band 1) : (f w).im ≤ (f x).im := by
    rcases lt_or_ge w.im s with t₀|t₀
    · exact (lo w a t₀).le.trans r
    rcases lt_or_ge t w.im with t₁|t₁
    · exact (hi w a t₁).le.trans r
    exact g w ⟨t₀,t₁⟩
  obtain ⟨w,b⟩ := (band_connected (lt_min l one_pos)).nonempty
  have a := band_thin (min_le_right _ _) b
  have j := lo w a (b.2.trans_le (min_le_left _ _))
  rw [band_max_im d.reg v max w a] at j
  exact j.not_ge r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
