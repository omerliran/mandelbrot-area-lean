module

public import MandelbrotArea.RouteStep
public import MandelbrotArea.PhaseContactBound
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
# Coverage from bounded-length chains of parameter disks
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

public theorem from_inside (m : ℕ) (l : 0 ≤ L) (u : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c x z : ℂ} {D : ℝ} {n : ℕ},
    c ∉ attracting → 0 < D → reach*D ≤ 2 → dist c x ≤ L*D → Walk n D m x z →
    Untouched x z D n → phaseValue x n z ≤ A →
    ∃ H : ↑components, period H = n+1 ∧ score c H ≤ T := by
  induction m generalizing L A with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro c x z D n _ p _ _ w e _
    have t := w.off p e
    cases w
    exact (t rfl).elim
  | succ m ih =>
    obtain ⟨B,_,q⟩ := site m
    obtain ⟨T,b,j⟩ := ih (show 0 ≤ L+1 by linarith) (limit_pos L B u)
    refine ⟨max T (((L+3)*limit L B A)^2),lt_of_lt_of_le b (le_max_left _ _),?_⟩
    intro c x z D n s p M d w e a
    cases w with
    | @take x y m g t r v =>
      have o := q s p M d t r v
      rcases o.step l u a e r with ⟨H,f,k⟩|⟨f,k⟩
      · exact ⟨_,f,k.trans (le_max_right _ _)⟩
      obtain ⟨H,F,K⟩ := j s p M (by linarith only [d,r,dist_triangle_right c y x]) v f k
      exact ⟨_,F,K.trans (le_max_left _ _)⟩

public theorem direct (s : c ∉ attracting) (p : 0 < D) (t : reach*D ≤ 2)
    (v : Pull c (reach*D) n g) (m : a ∈ ball c D) (e : g a = a)
    (u : 0 < A) (b : phaseValue c n (g c) ≤ A) :
    ∃ H : ↑components, period H = n+1 ∧ score c H ≤ (limit 0 5 A)^2 := by
  have l := mem_ball.mp m
  rw [dist_comm] at l
  have y := Marked.first_hit v (ball_subset_ball (by linarith only [p,width p] : D ≤ reach*D) m) e
  have d : 0 < dist c a := dist_pos.mpr fun z ↦ LocalSize.no_zero s n (z.symm ▸ y.hit)
  have z := mul_le_mul_of_nonneg_left l.le reach_pos.le
  have k := restrict v (ball_subset_ball z)
  have j : Site c c g n (dist c a) 0 5 := by
    refine ⟨s,d,z.trans t,by simp,by norm_num,k,fun w r ↦ ?_⟩
    have h : Marked.Close a (g a) n 1 := by rw [e]; exact Marked.contact a n
    have q := travel d (z.trans t) k (dist_comm a c).le r le_rfl h
    norm_num at q
    exact q
  have w := j.price le_rfl u b (a:=a) (mem_ball.mpr (by rw [dist_comm]; linarith)) e le_rfl
  obtain ⟨H,rfl,i⟩ := Sublevel.exact_center y
  refine ⟨H,i,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) ?_ 2⟩
  rw [jac,i,Nat.add_sub_cancel]
  exact w

public theorem estimate (m : ℕ) (u : 0 < A) :
    ∃ T : ℝ, 0 < T ∧ ∀ {c z : ℂ} {D : ℝ} {n : ℕ},
    c ∉ attracting → 0 < D → reach*D ≤ 2 → Walk n D m c z → phaseValue c n z ≤ A →
    ∃ H : ↑components, period H = n+1 ∧ score c H ≤ T := by
  obtain ⟨T,b,j⟩ := from_inside m (show (0:ℝ) ≤ 0 by norm_num) u
  refine ⟨max T ((limit 0 5 A)^2),lt_of_lt_of_le b (le_max_left _ _),?_⟩
  intro c z D n s p d w e
  by_cases r : Untouched c z D n
  · obtain ⟨H,t,a⟩ := j s p d (by simp) w r e
    exact ⟨_,t,a.trans (le_max_left _ _)⟩
  unfold Untouched at r
  push Not at r
  obtain ⟨g,t,rfl,a,m,o⟩ := r
  obtain ⟨_,q,a⟩ := direct s p d t m o u e
  exact ⟨_,q,a.trans (le_max_right _ _)⟩

public theorem coverage (m : ℕ) (u : 0 < A) (s : c ∉ attracting)
    (h : ∃ᶠ n in atTop, ∃ D : ℝ, 0 < D ∧ reach*D ≤ 2 ∧
      ∃ z, Walk n D m c z ∧ phaseValue c n z ≤ A) :
    Ample c := by
  obtain ⟨T,t,w⟩ := estimate m u
  apply infinite_scores t
  intro k
  have q := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨D,p,v,z,r,l⟩,y⟩ := (h.and_eventually q).exists
  obtain ⟨H,j,e⟩ := w s p v r l
  exact (y H e).not_ge ((Nat.le_succ _).trans j.ge)

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
