module

public import MandelbrotArea.PrefixRoot
public import MandelbrotArea.MarkedPath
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
# Holomorphic choice of the shorter preimage on an arbitrary open set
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

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

/-- Earlier centers on unrelated branches do not affect this local continuation. -/
public lemma local_choice (b : (quad c)^[j] y = 0)
    (e : ∀ i < j, (quad c)^[i] y ≠ 0) : ∃ R, 0 < R ∧ ∃ Y, Pull c R j Y ∧ Y c = y := by
  induction j generalizing y with
  | zero => exact ⟨1,one_pos,fun _ ↦ 0,⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩,b.symm⟩
  | succ j ih =>
    obtain ⟨R,p,g,k,d⟩ := ih (y:=quad c y) b (fun i l ↦ e (i+1) (by omega))
    have h := k.ana.fun_sub analyticOnNhd_id
    have a : g c - c ≠ 0 := by
      rw [d,quad,add_sub_cancel_right]
      exact pow_ne_zero 2 (e 0 (Nat.succ_pos j))
    have t := (h c (mem_ball_self p)).continuousAt.eventually_ne a
    obtain ⟨D,o,s⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds
      (mem_ball_self (x:=c) p)) t)
    have z : ball c D ⊆ ball c R := fun _ v ↦ (s v).1
    have w : Pull c D j g := ⟨k.ana.mono z,fun _ m ↦ k.ends _ (z m)⟩
    obtain ⟨g',u,_,v⟩ := (h.mono z).exists_root (fun _ m ↦ (s m).2) (by decide : (2:ℕ) ≠ 0)
    have q := v c (mem_ball_self o)
    rw [d,quad,add_sub_cancel_right] at q
    rcases eq_or_eq_neg_of_sq_eq_sq y (g' c) q with l|l
    · exact ⟨D,o,g',w.down g' u v,l.symm⟩
    exact ⟨D,o,-g',w.down (-g') u.neg (by simpa only [Pi.neg_apply,neg_sq] using v),l.symm⟩

variable {s : ℂ → ℝ}

public lemma continuous_slope (j : ℕ) (h : ContinuousAt g c) :
    ContinuousAt (fun z ↦ ‖mulAt z (g z) j‖) c :=
  (((continuous_orbit j).snd.norm).continuousAt.comp (continuousAt_id.prodMk_nhds h))

public theorem selection (op : IsOpen U) (h : ∀ t ∈ U, Prefix t (g t) j (s t))
    (a : ContinuousOn g U) (b : ContinuousOn s U) :
    ∃ Y, AnalyticOnNhd ℂ Y U ∧ ∀ t ∈ U, Chosen t (g t) (Y t) j (s t) := by
  choose! Y q using fun t m ↦ (h t m).choose
  refine ⟨Y,fun t m ↦ ?_,q⟩
  have l := h t m
  obtain ⟨R,p,W,u,e⟩ := local_choice (q t m).hit fun i k ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by have := l.pos; positivity) (l.far_chosen (q t m) k))
  have v := u.ana t (mem_ball_self p)
  have f := a.continuousAt (op.mem_nhds m)
  have d : ∀ᶠ z in 𝓝 t, dist (W z) (g z) * ‖mulAt z (g z) j‖ < 8*s z :=
    ((v.continuousAt.dist f).mul (continuous_slope j f)).eventually_lt
      (continuousAt_const.mul (b.continuousAt (op.mem_nhds m))) (by rw [e]; exact (q t m).small)
  apply v.congr
  filter_upwards [d,op.mem_nhds m,isOpen_ball.mem_nhds (mem_ball_self (x:=t) p)] with z d y w
  exact (h z y).unique ⟨u.ends _ w,d⟩ (q _ y)

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
