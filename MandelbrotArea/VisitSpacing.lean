module

public import MandelbrotArea.FirstVisitLoss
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Rapid growth between two visits in a short block

If the first j-i critical values have norm at least 5R, two
visits of indices i and j to the disk of radius R force the
dynamical derivative to at least double between them.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

public lemma omitted_center (p : 0 < R) (h : clearance c (n+1) (5*R))
    (k : ‖(quad c)^[n] x‖ ≤ R) :
    R ≤ dist x c * ‖mulAt c x n‖ := by
  let y := (quad c)^[n] x
  let r := 4*R
  have a : 0 < r := by unfold r; positivity
  let f : ℂ → ℂ := fun z ↦ y + (r:ℂ)*z
  have d : AnalyticOnNhd ℂ f disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have v (i) (l : i < n+1) : critical i c ∉ f '' disk := by
    rintro ⟨z,m,t⟩
    have b := h i l
    rw [← t] at b
    have u := b.trans (norm_add_le y ((r:ℂ)*z))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg a.le] at u
    have j := mul_lt_of_lt_one_right a (mem_ball_zero_iff.mp m)
    unfold r y at *
    linarith
  obtain ⟨g,w,b,t⟩ := ReturnJet.regular_lift d v (Nat.le_succ n)
    (show (quad c)^[n] x = f 0 by simp [f,y])
  have u : Pullback c y n r g := ⟨a,w,t⟩
  have m : c ∉ g '' disk := by
    rintro ⟨z,l,e⟩
    apply v n n.lt_succ_self
    exact ⟨_,l,by rw [← t z l,e,critical_eq]⟩
  have L := u.slope Charts.center_mem
  rw [b] at L
  have l : ‖deriv g 0‖/4 ≤ dist c (g 0) :=
    not_lt.mp fun w ↦ m (koebe_quarter u.ana u.inj (mem_ball.mpr w))
  rw [b,dist_comm] at l
  unfold r at L
  linarith [mul_le_mul_of_nonneg_left l (norm_nonneg (mulAt c x n))]

public theorem doubling (a : InfiniteReturns c) (p : 0 < R) (u : i < j)
    (h : clearance c (j-i) (5*R)) (l : ‖critical i c‖ ≤ R) (b : ‖critical j c‖ ≤ R) :
    2*‖dyn c i‖ ≤ ‖dyn c j‖ := by
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt u)
  rw [show j-i=n+1 by omega] at h
  have f : j = n+(i+1) := by omega
  have t : ‖(quad c)^[n] (critical (i+1) c)‖ ≤ R := by
    rw [critical_eq,← iterate_add_apply,← f,← critical_eq]
    exact b
  have v := omitted_center p h t
  rw [dist_eq_norm,critical_eq,iterate_succ_apply',← critical_eq,quad,add_sub_cancel_right,
    norm_pow] at v
  have q : 1 ≤ ‖critical i c‖ * ‖mulAt c (critical (i+1) c) n‖ := by
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (a.no_center i))
    rw [mul_one,← mul_assoc,← sq]
    exact l.trans v
  have g : dyn c j = mulAt c (critical (i+1) c) n * dyn c (i+1) := by
    rw [f,critical_eq]
    exact NeutralCycle.weight_add c c n (i+1)
  rw [g,norm_mul,dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c i))]

end
end MandelbrotArea.Periods.Renorm.Visits
