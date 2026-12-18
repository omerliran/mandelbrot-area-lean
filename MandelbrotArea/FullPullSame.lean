module

public import MandelbrotArea.FullPullAnnulus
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
# Overlap of inverse branches at successive stopping depths
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

variable {d e : ℝ}

@[expose] public def branch (d : ℝ) (g : ℂ → ℂ) (w : ℂ) := g (w / (d:ℂ))

public lemma normal (u : 0 < d) (m : w ∈ ball 0 d) : w/(d:ℂ) ∈ disk := by
  rw [Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,div_lt_one u]
  exact mem_ball_zero_iff.mp m

namespace Stop

variable (st : Stop c S n i d g)
include st

public lemma analytic (u : 0 < d) : AnalyticOnNhd ℂ (branch d g) (ball 0 d) :=
  fun x p ↦ (st.chart.source.ana _ (normal u p)).comp (f:=fun y : ℂ ↦ y/(d:ℂ))
    (analyticAt_id.div_const (x:=x))

public lemma solve (u : 0 < d) (m : w ∈ ball 0 d) :
    (quad c)^[i] (branch d g w) = w := by
  rw [branch,st.chart.solves _ (normal u m),linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr u.ne')]

public lemma identify (u : 0 < d) (m : z ∈ g '' disk) :
    branch d g ((quad c)^[i] z) = z := by
  obtain ⟨v,y,rfl⟩ := m
  rw [st.chart.solves v y,linear,branch,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr u.ne')]

public lemma at_end (u : 0 < d) (m : c ∈ S) :
    branch d g (critical n c) = (quad c)^[n-i] c := by
  have x := st.identify u (st.covers (mem_image_of_mem ((quad c)^[n-i]) m))
  rwa [← iterate_add_apply,Nat.add_sub_of_le st.le,← critical_eq] at x

public lemma at_hit (u : 0 < d) : branch d g (critical i c) = c := by
  rw [critical_eq]
  exact st.identify u st.hit

public theorem overlap (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (b : R ≤ d) (q : R ≤ e) (l : i ≤ j) :
    EqOn (branch d g) ((quad c)^[j-i] ∘ branch e f) (ball 0 (min d e)) := by
  have p := a.pos.trans_le b
  have t := a.pos.trans_le q
  have z : critical n c ∈ ball 0 (min d e) := by
    rw [critical_eq]
    exact ball_subset_ball (le_min b q) (a.wide.2.2.1 a.wide.2.1)
  have y : branch d g (critical n c) = ((quad c)^[j-i] ∘ branch e f) (critical n c) := by
    rw [comp_apply,w.at_end t a.wide.2.1,st.at_end p a.wide.2.1,← iterate_add_apply,
      show j-i+(n-j)=n-i by have := w.le;omega]
  have H : AnalyticOnNhd ℂ ((quad c)^[j-i] ∘ branch e f) (ball 0 (min d e)) :=
    fun x m ↦ ((Envelope.entire c (j-i)).analyticAt _).comp
      (w.analytic t _ (ball_subset_ball (min_le_right d e) m))
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((st.analytic p).mono (ball_subset_ball (min_le_left d e))) H
    (convex_ball _ _).isPreconnected z
  have mem : ((quad c)^[j-i] ∘ branch e f) (critical n c) ∈ g '' disk := by
    rw [← y,st.at_end p a.wide.2.1]
    exact st.covers (mem_image_of_mem _ a.wide.2.1)
  filter_upwards [(H _ z).continuousAt.eventually (st.chart.source_open.mem_nhds mem),
    isOpen_ball.mem_nhds z] with x xg m
  have l₁ := st.identify p xg
  rw [comp_apply,← iterate_add_apply,Nat.add_sub_of_le l,w.solve t
    (ball_subset_ball (min_le_right d e) m)] at l₁
  exact l₁

end Stop

namespace Stop

variable (st : Stop c S n i d g)
include st

public lemma orbit (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (b : R ≤ d) (q : R ≤ e) (l : i ≤ j) :
    g 0 = (quad c)^[j-i] (f 0) := by
  simpa only [branch,comp_apply,zero_div] using st.overlap w a b q l
    (mem_ball_self (lt_min (a.pos.trans_le b) (a.pos.trans_le q)))

public lemma time (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (b : R ≤ d) (q : R ≤ e) (l : i < j) : e ≤ ‖critical i c‖ := by
  by_contra! z
  have p := st.position a b
  have u : critical i c ∈ ball 0 (min d e) := mem_ball_zero_iff.mpr (lt_min p z)
  have v := st.overlap w a b q l.le u
  rw [st.at_hit (a.pos.trans_le b),comp_apply,branch] at v
  have y := normal (a.pos.trans_le q) (mem_ball_zero_iff.mpr z)
  have k := w.chart.slope y
  have φ := norm_pos_iff.mpr (w.chart.target.inj.deriv_ne_zero isOpen_ball y
    (w.chart.target.ana _ y))
  rw [← k] at φ
  obtain ⟨m,t⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt l).ne'
  rw [t,iterate_succ_apply',quad] at v
  exact point_nonzero (norm_pos_iff.mp (pos_of_mul_pos_left φ (norm_nonneg _)))
    m (by omega) (sq_eq_zero_iff.mp (add_eq_right.mp v.symm))

public theorem order (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (b : R ≤ d) (q : R ≤ e) : j ≤ i ↔ ‖critical i c‖ < e := by
  constructor
  · intro l
    rcases l.eq_or_lt with eq|h
    · rw [← eq];exact w.position a q
    exact (st.position a b).trans ((w.time st a q b h).trans_lt (w.position a q))
  exact fun y ↦ le_of_not_gt (fun l ↦ y.not_ge (st.time w a b q l))

public theorem value (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (b : R ≤ d) (q : R ≤ e) (l : i ≤ j) :
    branch d g (critical j c) = (quad c)^[j-i] c := by
  have m := w.position a q
  have z : critical j c ∈ ball 0 (min d e) :=
    mem_ball_zero_iff.mpr (lt_min ((w.order st a q b).mp l) m)
  rw [st.overlap w a b q l z,comp_apply,w.at_hit (a.pos.trans_le q)]

end Stop

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
