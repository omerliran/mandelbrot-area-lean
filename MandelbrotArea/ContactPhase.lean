module

public import MandelbrotArea.BranchUpper
public import MandelbrotArea.ContactCoverageTest
public import MandelbrotArea.PhysicalGrowth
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
# A bounded dynamical phase at a preimage forces a deep return or a bounded product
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

public lemma phase_eq (c x : ℂ) (n : ℕ) :
    phaseValue c n x = ‖mulAt c x n‖^2 * dist c x := by
  rw [phaseValue,mulAt,dist_eq_norm]

public lemma phase_drop (p : 0 < R) (k : 1 ≤ K) (e : (quad c)^[n] x = 0)
    (b : 32*K*dist c x*‖mulAt c x n‖ < R)
    (h : ∀ j < n, R ≤ ‖critical j c‖) :
    Deep c n K ∧ ‖dyn c (n+1)‖ ≤ 8*phaseValue c n x := by
  obtain ⟨g,s,rfl⟩ := Visits.land p e (fun i l ↦ by rw [dist_zero_right]; exact h i l)
  have y := s.slope Charts.center_mem
  change ‖mulAt c (g 0) n‖ * ‖deriv g 0‖ = R at y
  have a : 8*dist c (g 0) < ‖deriv g 0‖/4 := by
    have w := mul_le_mul_of_nonneg_right k (mul_nonneg
      (dist_nonneg (x:=c) (y:=g 0)) (norm_nonneg (mulAt c (g 0) n)))
    apply lt_of_mul_lt_mul_left _ (norm_nonneg (mulAt c (g 0) n))
    linarith only [b,w,y]
  have j : InjOn ((quad c)^[n]) (ball (g 0) (‖deriv g 0‖/4)) := by
    apply InjOn.mono (koebe_quarter s.ana s.inj)
    rintro _ ⟨z,m,rfl⟩ _ ⟨w,t,rfl⟩ d
    rw [s.solves _ m,s.solves _ t,add_right_inj] at d
    rw [mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') d]
  obtain ⟨l,d⟩ := physical_growth ((iterate_entire c n).mono (subset_univ _)) j a
  rw [e,dist_zero_right,← critical_eq,(state _ _ _).2.deriv] at l
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at d
  change ‖critical n c‖ ≤ 2*dist c (g 0)*‖mulAt c (g 0) n‖ at l
  change ‖dyn c n‖ ≤ 2*‖mulAt c (g 0) n‖ at d
  refine ⟨fun i t ↦ le_trans ?_ (h i t),?_⟩
  · linarith only [mul_le_mul_of_nonneg_left l (zero_le_one.trans k),b,p]
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two,phase_eq]
  linarith only [mul_le_mul l d (norm_nonneg _) (by positivity)]

public theorem phase_alternative (s : c ∉ attracting) (k : 1 ≤ K)
    (e : (quad c)^[n] x = 0) (v : phaseValue c n x ≤ A) :
    (Deep c n K ∧ ‖dyn c (n+1)‖ ≤ 8*A) ∨
    ∃ y, Earlier c n y ∧ ‖gauge c x y n‖ ≤ A + 10^122 * (32*K*A)^2 := by
  have d := LocalSize.no_zero s
  have m : 0 < ‖mulAt c x n‖ := norm_pos_iff.mpr (unramified (fun i l b ↦ by
    have q := e
    rw [show n = (n-i-1+1)+i by omega,iterate_add_apply,b,zero_start] at q
    exact d _ q))
  by_cases t : ∀ j < n, 32*K*dist c x*‖mulAt c x n‖ < ‖critical j c‖
  · left
    obtain ⟨R,o,b,h⟩ : ∃ R : ℝ, 0 < R ∧ 32*K*dist c x*‖mulAt c x n‖ < R ∧
        ∀ j < n, R ≤ ‖critical j c‖ := by
      by_cases z : n = 0
      · exact ⟨32*K*dist c x*‖mulAt c x n‖+1,by have := one_pos.trans_le k; positivity,
          by linarith,fun _ l ↦ by omega⟩
      obtain ⟨j,u,y⟩ := Finset.exists_min_image (Finset.range n) (fun i ↦ ‖critical i c‖)
        ⟨0,Finset.mem_range.mpr (Nat.pos_of_ne_zero z)⟩
      exact ⟨_,norm_pos_iff.mpr (d j),t j (Finset.mem_range.mp u),
        fun i l ↦ y i (Finset.mem_range.mpr l)⟩
    exact (phase_drop o k e b h).imp_right (fun y ↦ by linarith only [v,y])
  push Not at t
  obtain ⟨j,l,h⟩ := t
  have w : Carve.Clearance.Outside c n (1/2) := by
    intro H _ w m z
    apply s
    rw [← components_cover,← z]
    apply mem_iUnion.mpr
    refine ⟨H,?_⟩
    rw [← Dirichlet.image]
    exact ⟨w,mem_ball_zero_iff.mpr (by linarith),rfl⟩
  obtain ⟨y,b,r⟩ := Carve.Clearance.earlier w (by norm_num) le_rfl l
  right
  refine ⟨_,b,?_⟩
  rw [phase_eq] at v
  rw [gauge_norm]
  have f : ‖critical j c‖*‖mulAt c x n‖ ≤ 32*K*A := by
    linarith only [mul_le_mul_of_nonneg_right h m.le,
      mul_le_mul_of_nonneg_left v (show 0 ≤ 32*K by linarith)]
  have z := dist_triangle_left x y c
  rw [dist_comm c y] at z
  linarith only [v,mul_le_mul_of_nonneg_right r (sq_nonneg ‖mulAt c x n‖),
    pow_le_pow_left₀ (by positivity) f 2,mul_le_mul_of_nonneg_right z (sq_nonneg ‖mulAt c x n‖),
    sq_nonneg (32*K*A)]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
