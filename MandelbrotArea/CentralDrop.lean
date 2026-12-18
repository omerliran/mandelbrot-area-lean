module

public import MandelbrotArea.GuardedGap
public import MandelbrotArea.CentralInverse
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
# Earlier and current preimages from one round inverse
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

/-- A univalent inverse with both marked values a fixed distance from its edge. -/
public structure RoundTrip (c : ℂ) (n : ℕ) : Prop where
  inverse : ∃ g, CentralInverse c n (23/20 * ‖critical n c‖) g ∧ g (critical n c) = c
  slope : ‖critical n c‖ * ‖dyn c n‖ ≤ 30

namespace RoundTrip

variable (s : RoundTrip c n)
include s

public lemma positive : 0 < ‖critical n c‖ := by
  obtain ⟨g,h,_⟩ := s.inverse
  linarith only [h.pos]

public lemma former (l : j < n) :
    ∃ y, Earlier c n y ∧ dist y c ≤ 529^2 * ‖critical j c‖^2 := by
  obtain ⟨g,h,u⟩ := s.inverse
  let R := 23/20 * ‖critical n c‖
  have p : 0 < R := h.pos
  let v := critical n c / (R:ℂ)
  let f (z : ℂ) := (quad c)^[j] (g (R*z))
  have t : ‖v‖ = 20/23 := by
    have w := s.positive
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
    unfold R
    field_simp
  have d (z : ℂ) (m : z ∈ disk) : (R:ℂ)*z ∈ ball 0 R := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)
  have a : AnalyticOnNhd ℂ f disk := fun z m ↦
    (iterate_entire c j _ (mem_univ _)).comp
      ((h.ana _ (d _ m)).comp (analyticAt_const.mul analyticAt_id))
  have b : InjOn f disk := by
    intro x m y k e
    have z := congrArg ((quad c)^[n-j]) e
    unfold f at z
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l.le,
      h.inv _ (d _ m),h.inv _ (d _ k)] at z
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') z
  have e : 0 ∉ f '' disk := by
    rintro ⟨z,m,v⟩
    exact h.disjoint (d _ m) l v
  have k := Carve.compare_omitted a b e (by rw [t]; norm_num : ‖v‖ < 1)
  have m : ‖(quad c)^[j] (g 0)‖ ≤ 529 * ‖critical j c‖ := by
    rw [t,show f 0 = (quad c)^[j] (g 0) by simp [f],
      show f v = critical j c by
        unfold f
        rw [show (R:ℂ)*v = critical n c from
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),u,critical_eq]] at k
    linarith only [k]
  refine ⟨(quad c)^[j+1] (g 0),⟨n-(j+1),by omega,?_⟩,?_⟩
  · rw [← iterate_add_apply,Nat.sub_add_cancel l,h.inv _ (mem_ball_self p)]
  rw [iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) m 2).trans_eq (mul_pow _ _ _)

public lemma last (e : (quad c)^[n] x = 0) : ‖critical n c‖^2/1024 ≤ dist x c := by
  obtain ⟨g,h,u⟩ := s.inverse
  have p := s.positive
  let A := ‖critical n c‖
  have b : ball (critical n c) (3/20*A) ⊆ ball 0 (23/20*A) :=
    ball_subset_ball' (by rw [dist_zero_right]; unfold A; linarith)
  have z : critical n c ∈ ball 0 (23/20*A) := b (mem_ball_self (by unfold A; positivity))
  have d := congrArg norm (h.derivative z)
  rw [u,norm_mul,norm_one] at d
  change ‖dyn c n‖ * ‖deriv g (critical n c)‖ = 1 at d
  have l := mul_le_mul_of_nonneg_right s.slope (norm_nonneg (deriv g (critical n c)))
  rw [mul_assoc,d,mul_one] at l
  by_contra! k
  obtain ⟨y,m,rfl⟩ := koebe_quarter' (h.ana.mono b) (h.inj.mono b)
    (show x ∈ ball (g (critical n c)) _ by
      rw [mem_ball,u]
      unfold A
      linarith only [k,mul_le_mul_of_nonneg_left l p.le,sq_nonneg ‖critical n c‖])
  rw [h.inv _ (b m)] at e
  rw [e,mem_ball,dist_zero_left] at m
  unfold A at m
  linarith only [m,p]

public lemma deep (u : 1 ≤ B) (k : 1024*529^2*K^2 ≤ B) (w : Drop c n B) :
    Deep c n K := by
  intro j l
  obtain ⟨x,e,d⟩ := w
  obtain ⟨y,b,t⟩ := s.former l
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  linarith only [(d _ b).trans t,
    mul_le_mul_of_nonneg_left (s.last e) (zero_le_one.trans u),
    mul_le_mul_of_nonneg_right k (sq_nonneg ‖critical n c‖)]

end RoundTrip

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
