module

public import MandelbrotArea.RouteCurve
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
# Coverage from paths with a fixed ratio of clearance to length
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
namespace Route

public theorem tube_estimate (p : 0 < δ) (u : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Tube c n δ A →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ K := by
  obtain ⟨m,v⟩ := exists_nat_ge (reach/δ)
  obtain ⟨B,b,w⟩ := estimate m u
  obtain ⟨J,j,o⟩ := meeting_estimate one_pos u
  refine ⟨max B J,lt_of_lt_of_le b (le_max_left _ _),?_⟩
  rintro c n s ⟨T,γ,Z,l,rfl,h,k,a,r,t,e,d⟩
  have y := right_mem_Icc.mpr l.le
  have z := t T y
  rw [e,← critical_eq] at z
  rcases n.eq_zero_or_pos with i|i
  · subst n
    have g : Pull (γ 0) ((1+1)*dist (γ 0) (γ T)) 0 (fun _ ↦ 0) :=
      ⟨analyticOnNhd_const,fun _ _ ↦ rfl⟩
    have g' : Z 0 = 0 := t 0 (left_mem_Icc.mpr l.le)
    rw [g'] at d
    obtain ⟨H,f,K⟩ := o s (show Meeting (γ 0) (γ T) 0 1 A from
      ⟨z,fun _ _ _ j ↦ (Nat.not_lt_zero _ j).elim,_,g,(show γ T = 0 from z).symm,d⟩)
    exact ⟨_,f,K.trans (le_max_right _ _)⟩
  have q := reach_pos
  let D := δ*T/reach
  have d₀ : 0 < D := by unfold D; positivity
  have d₁ : reach*D = δ*T := mul_div_cancel₀ _ q.ne'
  have d₂ : δ*T ≤ 2 := by
    obtain ⟨g,v,j⟩ := r _ y
    have t := Marked.first_hit v (mem_ball_self (by positivity)) (j.trans e)
    have b : δ*T ≤ ‖γ T‖ := by
      by_contra! i₁
      have m : (0:ℂ) ∈ ball (γ T) (δ*T) := by rwa [mem_ball,dist_zero_left]
      exact v.off_value i le_rfl m (v.ends 0 m)
    exact b.trans ((Transverse.Post.of_center z t.earlier).bounded 0 (Nat.zero_le _))
  have d₃ : T-0 ≤ m*D := by
    apply le_of_mul_le_mul_left _ q
    have b := (div_le_iff₀ p).mp v
    rw [mul_left_comm reach (m:ℝ),d₁]
    linarith only [mul_le_mul_of_nonneg_right b l.le]
  have f := discretize d₀ l.le d₃ h k a (fun x i ↦ by rw [d₁]; exact r x i) t e
  obtain ⟨H,i,K⟩ := w s d₀ (by linarith only [d₂,d₁,width d₀,d₀]) f d
  exact ⟨_,i,K.trans (le_max_left _ _)⟩

public theorem tube_coverage (p : 0 < δ) (u : 0 < A) (s : c ∉ attracting)
    (h : ∃ᶠ n in atTop, Tube c n δ A) : Ample c := by
  obtain ⟨T,t,w⟩ := tube_estimate p u
  apply infinite_scores t
  intro k
  have q := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,r,y⟩ := (h.and_eventually q).exists
  obtain ⟨H,j,e⟩ := w s r
  exact (y H e).not_ge ((Nat.le_succ _).trans j.ge)

public theorem path_estimate (p : 0 < δ) (u : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Path c n δ A →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ K := by
  obtain ⟨K,k,w⟩ := tube_estimate p u
  exact ⟨K,k,fun s v ↦ w s (v.tube p)⟩

public theorem path_coverage (p : 0 < δ) (u : 0 < A) (s : c ∉ attracting)
    (h : ∃ᶠ n in atTop, Path c n δ A) : Ample c :=
  tube_coverage p u s (h.mono fun _ v ↦ v.tube p)

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
