module

public import MandelbrotArea.CentralDrop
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
# A fixed exclusion radius for a center near a univalent return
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

open Cluster

public lemma nearest_gap (o : c ∉ attracting) (w : 0 < δ)
    (p : critical n a = 0) (f : clear a ((2+δ)*dist c a) n) :
    period (closest c n) = n+1 ∧ Gap c (closest c n) δ := by
  have d : proximity c n ≤ dist c a := by
    obtain ⟨H,rfl,u⟩ := LocalSize.hit p
    exact (closest_spec c n).2 H (Nat.le_of_dvd (Nat.succ_pos _) u)
  have v : clear c ((1+δ)*proximity c n) n := by
    intro x l
    apply f
    apply mem_ball.mpr
    have h := mul_le_mul_of_nonneg_left d (show 0 ≤ 1+δ by positivity)
    linarith only [mem_ball.mp l,h,dist_triangle x c a]
  have j := (closest_spec c n).1.eq_or_lt.resolve_right (by
    intro t
    have b := period_pos (closest c n)
    exact v _ (mem_ball.mpr ((dist_comm _ _).trans_lt
      (lt_mul_of_one_lt_left (proximity_pos o n) (by linarith))))
      _ (by omega : period (closest c n)-1<n) (central_hit _).hit)
  exact ⟨j,by rw [Gap,j,Nat.add_sub_cancel]; exact ⟨gap_clear _ _,v⟩⟩

public theorem constant_gap :
    ∃ D T : ℝ, 1 ≤ D ∧ 0 < T ∧ ∀ {c a : ℂ} {n : ℕ}, c ∉ attracting →
      RoundTrip c n → critical n a = 0 → clear a (D*dist c a) n →
      period (closest c n) = n+1 ∧ score c (closest c n) ≤ T := by
  obtain ⟨K,C,_,t,u⟩ := estimate one_pos (show (0:ℝ) < 60 by norm_num)
  let B := 1+1024*529^2*K^2
  have l : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have e := Preimages.cost_large l
  refine ⟨2+Preimages.cost B,C^2,by linarith,by positivity,?_⟩
  intro c a n o h p f
  obtain ⟨j,g⟩ := nearest_gap o (one_pos.trans_le e) p f
  have m : Deep c (period (closest c n)-1) K := by
    have i : period (closest c n)-1 = n := by omega
    rw [i]
    by_cases b : 0 < n
    · refine h.deep l (by unfold B; linarith) ?_
      rw [← i]
      exact Preimages.drop_of_gap o (by omega) l le_rfl g
    intro j l
    omega
  have z : ‖dyn c (period (closest c n))‖ ≤ 60 := by
    rw [j,dyn_succ,norm_mul,norm_mul,Complex.norm_two]
    linarith only [h.slope]
  exact ⟨j,pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (u o (g.weaken e) m z) 2⟩

public theorem fixed_coverage :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, RoundTrip c n ∧ ∃ a, critical n a = 0 ∧ clear a (D*dist c a) n) →
        Ample c := by
  obtain ⟨D,T,s,t,h⟩ := constant_gap
  refine ⟨D,s,fun o v ↦ infinite_scores t ?_⟩
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨l,_,p,f⟩,y⟩ := (v.and_eventually m).exists
  obtain ⟨j,e⟩ := h o l p f
  exact (y _ e).not_ge ((Nat.le_succ _).trans j.ge)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
