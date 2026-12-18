module

public import MandelbrotArea.ContactDirection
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
# Conjugate contacts force a definite relative distance from a real base
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky
open scoped ComplexConjugate
variable {R r b y : ℝ} {n j m : ℕ} {g : ℂ → ℂ} {u : ℂ}

open Renorm.Visits.Punctures.Contacts.Route

public theorem contact_shell (p : 0 < R) (k : R ≤ 2) (h : Pull t R n g)
    (d : conj (g t) = g t) (l : u ∈ ball (t:ℂ) R) (e : g u = u) (j : conj u ≠ u) :
    R ≤ reach*dist u t := by
  by_contra! v
  have b := reach_pos
  let D := R / reach
  have a : 0 < D := by unfold D; positivity
  have w : reach*D = R := mul_div_cancel₀ _ b.ne'
  have q : dist u t < D := (lt_div_iff₀ b).mpr (by rwa [mul_comm])
  have y : Pull t (reach*D) n g := w.symm ▸ h
  have o := based a (w.le.trans k) y (a:=u) (by linarith only [a,q]) e
  have r := (reflected_root p h d l).trans (congrArg (conj : ℂ → ℂ) e)
  have z : dist (conj u) t = dist u t := by
    rw [dist_eq_norm,dist_eq_norm,← Complex.norm_conj (u-(t:ℂ)),map_sub,Complex.conj_ofReal]
  exact j (o.unique (mem_ball.mpr (by
    linarith only [z,q,dist_triangle_right (conj u) u (t:ℂ),margin a,a])) r).symm

public lemma point_mark (w : Row c q) (l : t ∈ Icc c w.record.root)
    (v : j+i=q-1) :
    (quad (t:ℂ))^[j] (mark q (q-1) t) = (mark q i t:ℂ) := by
  induction j generalizing i with
  | zero => rw [iterate_zero_apply,← v,Nat.zero_add]
  | succ j ih =>
    rw [iterate_succ_apply',ih (i:=i+1) (by omega),quad,mark_step (i:=i) (mark_shadow w l) (by omega),
      Complex.ofReal_add,Complex.ofReal_pow]

public lemma mark_above (w : Row c q) (l : t ∈ Icc c w.record.root)
    (b : i < q-1) : t < mark q i t := by
  have h := mark_shadow w l
  rw [mark_step h b]
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero (mark_ne h b))

public lemma later (w : Row c q) (l : t ∈ Icc c w.record.root)
    (u : i < q-1) (b₁ : t < b) (e : critical i b = 0) : w.record.root < b := by
  rw [crit_Q,Complex.ofReal_eq_zero] at e
  rcases lt_trichotomy b w.record.root with r|r|r
  · exact (w.record.leg.free b ⟨l.1.trans b₁.le,r⟩ _ (Nat.succ_pos _) (by omega) e).elim
  · exact (w.record.hit.first _ (Nat.succ_pos _) (by omega) (r ▸ e)).elim
  exact r

end
end MandelbrotArea.Rigidity.Segment
