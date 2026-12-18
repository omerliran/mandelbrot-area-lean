module

public import MandelbrotArea.RadicalWords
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

/-!
# Continuation over the whole real ray to the left of a center
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public lemma single_crossing {f : ℝ → ℝ} (h : Continuous f) (u : f a ≤ 0)
    (p : ∀ x ≤ a, f x = 0 → ∃ d : ℝ, 0 < d ∧ HasDerivAt f d x)
    (e : t < a) : f t < 0 := by
  by_contra! m
  have g : ∃ y < a, 0 < f y := by
    rcases m.eq_or_lt with m|m
    · obtain ⟨d,b,l⟩ := p t e.le m.symm
      obtain ⟨r,w,k⟩ := ((l.tendsto_slope_zero_right.eventually (lt_mem_nhds b)).and
        (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (a-t) from Ioo_mem_nhdsGT (sub_pos.mpr e))).exists
      refine ⟨t+r,by linarith [k.2],?_⟩
      change 0 < r⁻¹ * (f (t+r) - f t) at w
      rw [← m,sub_zero] at w
      exact pos_of_mul_pos_right w (inv_pos.mpr k.1).le
    · exact ⟨t,e,m⟩
  obtain ⟨y,l,q⟩ := g
  obtain ⟨x,⟨⟨b,r⟩,v⟩,k⟩ := (isCompact_Icc.inter_right (isClosed_le h
    (continuous_const (y:=(0:ℝ))))).exists_isMinOn (f:=id)
    ⟨a,right_mem_Icc.mpr l.le,u⟩ continuousOn_id
  have j : y < x := lt_of_le_of_ne b (by rintro rfl; exact q.not_ge v)
  have z : ∀ᶠ t in 𝓝[<] x, f t < 0 := by
    rcases (show f x ≤ 0 from v).lt_or_eq with w|w
    · exact (h.continuousAt.eventually (gt_mem_nhds w)).filter_mono nhdsWithin_le_nhds
    obtain ⟨d,z,s⟩ := p x r w
    have m := (hasDerivAt_iff_tendsto_slope.mp s).mono_left
      (nhdsWithin_mono x (show Iio x ⊆ {x}ᶜ from fun _ h ↦ ne_of_lt h))
    filter_upwards [m.eventually (lt_mem_nhds z),self_mem_nhdsWithin] with t ht hx
    change 0 < _root_.slope f x t at ht
    rw [slope_def_field,w,sub_zero] at ht
    exact ((div_pos_iff.mp ht).resolve_left (fun u ↦
      (sub_neg.mpr (show t < x from hx)).not_ge u.2.le)).1
  obtain ⟨t,v,w⟩ := (z.and (show ∀ᶠ t in 𝓝[<] x, t ∈ Ioo y x from Ioo_mem_nhdsLT j)).exists
  exact w.2.not_ge (k (a:=t) ⟨⟨w.1.le,w.2.le.trans r⟩,v.le⟩)

public lemma left (p : Signs σ) (h : valid σ n a) (u : a ≤ pull σ n a) (e : t < a) :
    t < pull σ n t := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    have g (x) (hx : x ≤ a) : valid σ n x := by
      rcases hx.eq_or_lt with rfl|f
      · exact h
      intro i hi
      exact ih i hi (fun j l ↦ h j (l.trans hi)) (h i hi).le f
    exact sub_neg.mp (single_crossing (f:=fun t ↦ t - pull σ n t)
      (continuous_id.sub (pull_continuous _ _)) (sub_nonpos.mpr u)
        (fun x l r ↦ crossing p (g x l) (sub_eq_zero.mp r).symm) e)

public lemma center (p : Hit a q) : valid (word a q) (q-1) a ∧
    pull (word a q) (q-1) a = a := by
  have m := at_center p
  refine ⟨fun i l ↦ ?_,by rw [pull_word,start m p.pos,Complex.ofReal_re]⟩
  rw [pull_word,mark_step m l]
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero (mark_ne m l))

public lemma full (p : Hit a q) (e : t < a) : valid (word a q) q t := by
  intro i l
  have h := center p
  rcases (show i ≤ q-1 by omega).eq_or_lt with b|b
  · rw [b]
    exact left (word_signs _ _) h.1 h.2.ge e
  exact left (word_signs _ _) (fun j u ↦ h.1 j (u.trans b)) (h.1 i b).le e

public lemma nonpositive (p : Hit a q) : a ≤ 0 := by
  have h := p.pos
  have m := center p
  by_cases g : q = 1
  · subst q
    simpa [pull] using m.2.ge
  · exact (m.1 0 (by omega)).le

end Radical

end
end MandelbrotArea.Rigidity.Segment
