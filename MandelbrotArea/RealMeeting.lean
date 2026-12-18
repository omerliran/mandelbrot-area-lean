module

public import MandelbrotArea.PhaseContactBound
public import MandelbrotArea.ShadowBound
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
# The branch through the canonical center is the real branch on the segment
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky

variable {R δ : ℝ} {n : ℕ} {g : ℂ → ℂ}

public lemma pull_signs (e : g a = a) (l : c ≤ a)
    (sub : ∀ t ∈ Icc c a, (t:ℂ) ∈ ball z R)
    (pull : Pull z R n g) (free : clear z R n) (u : i ≤ n) : ∀ t ∈ Icc c a,
    (Rigidity.point g i t).im = 0 ∧ (i < n → 0 < (Rigidity.point g i t).re * Q a (i+1)) := by
  induction u using Nat.decreasingInduction with
  | self =>
    intro t ht
    rw [show Rigidity.point g n t = 0 from pull.ends _ (sub t ht)]
    simp
  | of_succ i u ih =>
    have p : ContinuousOn (fun t : ℝ ↦ Rigidity.point g i t) (Icc c a) :=
      (marks pull (Nat.le_of_succ_le u)).ana.continuousOn.comp
        Complex.continuous_ofReal.continuousOn sub
    have d : Rigidity.point g i a = Q a (i+1) := (meet e _).trans (crit_Q _ _)
    have w := signs_on p l (by rw [d,Complex.ofReal_im]) (fun t ht ↦ by
      have k := marks_apart free pull u le_rfl _ (sub t ht)
      rw [show Rigidity.point g n t = 0 from pull.ends _ (sub t ht)] at k
      exact k) (fun t ht ↦ by
        simpa only [point_succ,Complex.add_im,Complex.ofReal_im,add_zero] using (ih t ht).1)
    intro t ht
    have v := w t ht
    rw [d,Complex.ofReal_re] at v
    exact ⟨v.1,fun _ ↦ v.2⟩


public lemma on_segment (w : Row c q) (e : g w.record.root = w.record.root)
    (l : (w.record.root:ℂ) ∈ ball (c:ℂ) R)
    (pull : Pull c R (q-1) g) (free : clear c R (q-1)) : Shadow c q (g c) := by
  have h := w.record.leg.lt.le
  have k (t) (m : t ∈ Icc c w.record.root) : (t:ℂ) ∈ ball (c:ℂ) R := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr m.1)]
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h)] at l
    linarith only [l,m.2]
  have j := left_mem_Icc.mpr h
  refine ⟨pull.ends _ (k c j),fun i _ v ↦
    (pull_signs e h k pull free (i:=i-1) (by omega) c j).1,?_⟩
  intro i p v
  have r := (pull_signs e h k pull free (i:=i-1) (by omega) c j).2 (by omega)
  rw [Nat.sub_add_cancel p] at r
  exact RealBounds.pos_trans r (pos_swap (w.record.same p v))

@[expose] public def ahead (w : Row c q) (δ : ℝ) :=
  clear c ((1+δ) * dist (c:ℂ) (w.record.root:ℂ)) (q-1)

public theorem meeting (w : Row c q) (p : 0 < δ) (h : ahead w δ) :
    Meeting c w.record.root (q-1) δ 128 := by
  have d : 0 < dist (c:ℂ) (w.record.root:ℂ) := dist_pos.mpr (by
    exact_mod_cast w.record.leg.lt.ne)
  have b : (w.record.root:ℂ) ∈ ball (c:ℂ) ((1+δ)*dist (c:ℂ) (w.record.root:ℂ)) :=
    mem_ball.mpr ((dist_comm _ _).trans_lt (lt_mul_of_one_lt_left d (by linarith)))
  have e : critical (q-1) (w.record.root:ℂ) = 0 := by
    rw [crit_Q,Nat.sub_add_cancel w.pos,w.record.hit.vanishes,Complex.ofReal_zero]
  obtain ⟨g,s,m⟩ := Visits.Punctures.extend h b le_rfl ((critical_eq _ _).symm.trans e)
  exact ⟨e,h,g,s,m,(on_segment w m b s h).phase w⟩

end
end MandelbrotArea.Rigidity.Segment
