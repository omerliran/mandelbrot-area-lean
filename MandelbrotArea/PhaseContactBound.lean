module

public import MandelbrotArea.ContactPhase
public import MandelbrotArea.CenterGains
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
# A bound for a branch hitting a center after any fixed gap in parameter distance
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

open Cluster

open Preimages

public structure Meeting (c a : ℂ) (n : ℕ) (δ A : ℝ) : Prop where
  hit : critical n a = 0
  free : clear c ((1+δ)*dist c a) n
  follows : ∃ g, Pull c ((1+δ)*dist c a) n g ∧ g a = a ∧ phaseValue c n (g c) ≤ A

public lemma Meeting.nearest (h : Meeting c a n δ A) (s : c ∉ attracting) (p : 0 < δ) :
    period (closest c n) = n+1 ∧ Gap c (closest c n) δ := by
  have d : proximity c n ≤ dist c a := by
    obtain ⟨H,rfl,u⟩ := LocalSize.hit h.hit
    exact (closest_spec c n).2 H (Nat.le_of_dvd (Nat.succ_pos _) u)
  have v : clear c ((1+δ)*proximity c n) n := fun _ t ↦
    h.free _ (ball_subset_ball (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 1+δ)) t)
  have j := (closest_spec c n).1.eq_or_lt.resolve_right (by
    intro t
    have b := period_pos (closest c n)
    exact v _ (mem_ball.mpr ((dist_comm _ _).trans_lt
      (lt_mul_of_one_lt_left (proximity_pos s n) (by linarith))))
      _ (by omega : period (closest c n)-1<n) (central_hit _).hit)
  exact ⟨j,by rw [Gap,j,Nat.add_sub_cancel]; exact ⟨gap_clear _ _,v⟩⟩

public theorem meeting_estimate (p : 0 < δ) (u : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c a : ℂ} {n : ℕ}, c ∉ attracting → Meeting c a n δ A →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ T := by
  obtain ⟨K,C,k,b,j⟩ := estimate p (show 0 < 8*A by positivity)
  obtain ⟨L,t,f⟩ := gauge_score (show 0 ≤ 7/δ by positivity)
    (show 0 < A + 10^122 * (32*K*A)^2 by positivity)
  refine ⟨(C+L)^2,by positivity,?_⟩
  intro c a n s h
  obtain ⟨g,w,o,e⟩ := h.follows
  have v : 0 < dist c a := dist_pos.mpr fun z ↦ LocalSize.no_zero s n (z.symm ▸ h.hit)
  rcases phase_alternative s k (w.ends _ (mem_ball_self (by positivity))) e with m|⟨y,m,d⟩
  · obtain ⟨l,r⟩ := h.nearest s p
    have z := j s r (by rw [l,Nat.add_sub_cancel]; exact m.1) (by rw [l]; exact m.2)
    exact ⟨_,l,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
      (z.trans (le_add_of_nonneg_right t.le)) _⟩
  have a' : FirstHit a n := ⟨h.hit,h.free a (mem_ball.mpr (by
    rw [dist_comm]; exact lt_mul_of_one_lt_left v (by linarith)))⟩
  obtain ⟨H,rfl,i⟩ := Sublevel.exact_center a'
  have z := f s (show 0 < δ*dist c (central H).val/7 by positivity)
    (r:=dist c (central H).val) (by linarith : dist c (central H).val +
      7*(δ*dist c (central H).val/7) ≤ (1+δ)*dist c (central H).val)
    (by field_simp; exact le_rfl) h.free w (H:=H) (mem_closedBall.mpr (dist_comm _ _).le)
    (by omega) o m d
  exact ⟨_,i,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (z.trans (le_add_of_nonneg_left b.le)) _⟩

public theorem meeting_coverage (p : 0 < δ) (u : 0 < A) (s : c ∉ attracting)
    (h : ∃ᶠ n in atTop, ∃ a, Meeting c a n δ A) : Ample c := by
  obtain ⟨T,t,w⟩ := meeting_estimate p u
  apply infinite_scores t
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨a,v⟩,y⟩ := (h.and_eventually m).exists
  obtain ⟨H,j,e⟩ := w s v
  exact (y H e).not_ge ((Nat.le_succ _).trans j.ge)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
