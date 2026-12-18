module

public import MandelbrotArea.AnalyticConnect
public import MandelbrotArea.LinearBridge
public import MandelbrotArea.PullRegular
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Moving a marked preimage over a connected open parameter region

Other preimage branches may ramify. A holomorphic solution of the
landing equation is regular and all its orbit marks are distinct.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

open Schottky Rigidity

public structure Route (U : Set ℂ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  op : IsOpen U
  conn : IsPreconnected U
  ana : AnalyticOnNhd ℂ g U
  ends : ∀ x ∈ U, (quad x)^[n] (g x) = 0
  small : ∀ x ∈ U, ‖x‖ ≤ 3
  near : ∀ i, 0 < i → i ≤ n → ∀ x ∈ U, 2 * ‖x - g x‖ < ‖g x - Rigidity.point g i x‖

@[expose] public def link (F g : ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => fun s ↦ g (F s.1) + s.2 * (F s.1 - g (F s.1))
  | i+1 => fun s ↦ Rigidity.point g (i+1) (F s.1)

public lemma link_zero (F g : ℂ → ℂ) (i : ℕ) (z : ℂ) :
    link F g i (z,0) = Rigidity.point g i (F z) := by
  cases i <;> simp [link,Rigidity.point]

public lemma link_fixed (e : g (F z) = F z) (i : ℕ) (w : ℂ) :
    link F g i (z,w) = critical i (F z) := by
  cases i with
  | zero => simp [link,e,critical]
  | succ => exact meet e _

namespace Route
variable (h : Route U n g)
include h

public lemma local_pull (u : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Pull x r n g := by
  obtain ⟨r,d,s⟩ := Metric.isOpen_iff.mp h.op x u
  exact ⟨r,d,h.ana.mono s,fun t ht ↦ h.ends t (s ht)⟩

public lemma control (p : i ≤ n) (u : x ∈ U) : ‖Rigidity.point g i x‖ ≤ 3 := by
  obtain ⟨r,d,k⟩ := h.local_pull u
  exact preimage_bound (h.small _ u) ((marks k p).ends _ (mem_ball_self d))

variable (mapping : MapsTo F (ball 0 r) U)
include mapping

public lemma analytic (s : AnalyticOnNhd ℂ F (ball 0 r)) (p : i ≤ n) :
    AnalyticOnNhd ℂ (link F g i) (bidisk r) := by
  intro t ht
  have u : AnalyticAt ℂ (fun a : ℂ × ℂ ↦ F a.1) t :=
    (s _ ht.1).comp_of_eq analyticAt_fst rfl
  cases i with
  | zero =>
    have v := (h.ana _ (mapping ht.1)).comp_of_eq u rfl
    exact v.add (analyticAt_snd.mul (u.sub v))
  | succ i =>
    obtain ⟨R,d,k⟩ := h.local_pull (mapping ht.1)
    exact ((marks k p).ana _ (mem_ball_self d)).comp_of_eq u rfl

public lemma change_bound (v : 0 < i) (l : i ≤ n) {s : ℂ × ℂ} (t : s ∈ bidisk r) :
    ‖s.2 * (F s.1 - g (F s.1))‖ < ‖g (F s.1)-Rigidity.point g i (F s.1)‖ := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp t.2).le
    (norm_nonneg _)).trans_lt (h.near _ v l _ (mapping t.1))

public lemma bound (v : 0 < n) (p : i ≤ n) (s : ℂ × ℂ) (t : s ∈ bidisk r) :
    ‖link F g i s‖ ≤ 8 := by
  cases i with
  | zero =>
    have e := h.change_bound mapping v le_rfl t
    have w : Rigidity.point g n (F s.1) = 0 := h.ends _ (mapping t.1)
    rw [w,sub_zero] at e
    have l : ‖g (F s.1)‖ ≤ 3 := h.control (Nat.zero_le _) (mapping t.1)
    exact (norm_add_le _ _).trans (by linarith)
  | succ i => exact (h.control p (mapping t.1)).trans (by norm_num)

public lemma apart (p : i < j) (u : j ≤ n) (s : ℂ × ℂ) (t : s ∈ bidisk r) :
    link F g i s ≠ link F g j s := by
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro e
      have k := h.change_bound mapping p u t
      rw [← show link F g (j+1) s = Rigidity.point g (j+1) (F s.1) from rfl,
        ← e,link,sub_add_cancel_left,norm_neg] at k
      exact lt_irrefl _ k
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨r,d,k⟩ := h.local_pull (mapping t.1)
      exact k.apart p u (mem_ball_self d)

end Route

public theorem Route.unique (h : Route U n g) (u : a ∈ U) (p : b ∈ U)
    (e : g a = a) (w : g b = b) : a = b := by
  rcases n.eq_zero_or_pos with v|v
  · subst n
    have c : g a = 0 := h.ends _ u
    have d : g b = 0 := h.ends _ p
    exact (e.symm.trans c).trans (w.symm.trans d).symm
  obtain ⟨r,z,F,d,x,s,m,l,k⟩ := connector h.op h.conn u p
  have y : Bridge a b z n r (link F g) := by
    refine ⟨d,x,fun _ ↦ h.analytic m s,fun _ ↦ h.bound m v,fun _ _ ↦ h.apart m,?_,?_,?_,?_⟩
    · intro t ht
      cases n with
      | zero => omega
      | succ n => exact h.ends _ (m ht.1)
    · intro i _ q _
      exact (link_fixed (F:=F) (g:=g) (z:=0) (by rwa [l]) i q).trans (congrArg _ l)
    · intro i _ q _
      exact (link_fixed (F:=F) (g:=g) (z:=z) (by rwa [k]) i q).trans (congrArg _ k)
    · intro i hi t ht
      rw [link_zero]
      simp only [link,Rigidity.point_succ,one_mul]
      ring
  exact y.rigid

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
