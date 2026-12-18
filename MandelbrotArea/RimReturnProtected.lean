module

public import MandelbrotArea.RimReturnEnlarged
public import MandelbrotArea.CenterClearance
public import MandelbrotArea.OmittedGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform protection of the moving preimage, including the center
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {R : ℝ} {g : ℂ → ℂ}

public structure Protected (t : ℝ) (q : ℕ) (z : ℂ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  shadow : Shadow t q z
  chart : CentralInverse (t:ℂ) (q-1) R g
  origin : g 0 = z
  critical : g (Q t q) = t
  margin : 23/20*size t q z ≤ R
  product : 1 ≤ 4*R*realWeight t z q

public theorem center (h : Hit t q) : ∃ R g, Protected t q t R g := by
  have b : Visits.FirstHit (t:ℂ) (q-1) := ⟨h.complex.1,h.complex.2⟩
  let R := 1/(4*‖dyn t (q-1)‖)
  have p : 0 < R := b.separated.pos
  have d := norm_pos_iff.mpr b.regular
  have k : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  obtain ⟨g,u⟩ := b.separated.pull (Nat.zero_le _)
  have a (x : ℂ) (l : x ∈ ball 0 R) : x/(R:ℂ) ∈ disk := by
    apply mem_ball_zero_iff.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p]
    exact mem_ball_zero_iff.mp l
  let f := fun x : ℂ ↦ g (x/(R:ℂ))
  have H : CentralInverse (t:ℂ) (q-1) R f := by
    refine ⟨p,fun x l ↦ (u.1.ana _ (a x l)).comp_of_eq
      (show AnalyticAt ℂ (fun w ↦ w/(R:ℂ)) x from analyticAt_id.div analyticAt_const k) rfl,?_⟩
    intro x l
    have v := u.1.solves _ (a x l)
    rw [Nat.sub_zero,b.hit,zero_add] at v
    exact v.trans (mul_div_cancel₀ _ k)
  have v : f 0 = (t:ℂ) := by
    rw [show f 0=g (0/(R:ℂ)) from rfl,zero_div,u.2]
    rfl
  refine ⟨R,f,at_center h,H,v,by rw [h.vanishes,Complex.ofReal_zero,v],?_,?_⟩
  · simpa [size,h.vanishes] using p.le
  change 1 ≤ 4*R*‖dyn t (q-1)‖
  unfold R
  field_simp
  exact le_rfl

public theorem inside (w : Row c q) (p : 1 < q) (b : t ∈ Ico c w.record.root)
    (s : Shadow t q z) : ∃ R g, Protected t q z R g := by
  obtain ⟨m,v⟩ := nearest t p
  have l := v.product w b s
  have r := w.along b
  rcases le_total (23/20*size t q z) m with a|a
  · obtain ⟨g,h,e⟩ := v.chart r
    exact ⟨m,g,s,h,(Shadow.of_inverse h e (v.gap r)).unique s,e,a,l⟩
  obtain ⟨g,h,e⟩ := enlarged w b s
  exact ⟨_,g,s,h,(Shadow.of_inverse h e (larger w b)).unique s,e,le_rfl,
    l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by norm_num))
      (show 0 ≤ realWeight t z q from norm_nonneg _))⟩

public theorem protected_chart (w : Row c q) (p : 1 < q)
    (b : t ∈ Icc c w.record.root) (s : Shadow t q z) :
    ∃ R g, Protected t q z R g := by
  rcases b.2.eq_or_lt with l|l
  · subst t
    rw [s.unique (at_center w.record.hit)]
    exact center w.record.hit
  exact inside w p ⟨b.1,l⟩ s

end Inverse

end
end MandelbrotArea.Rigidity.Segment
