module

public import MandelbrotArea.BackwardBudget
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Cutting and extending prescribed inverse branches
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

@[expose] public def Inverse (c w z : ℂ) (n : ℕ) (R : ℝ) :=
  ∃ g, Pullback c w n R g ∧ g 0 = z

public lemma trivial_inverse (w : ℂ) (h : 0 < R) : Inverse c w w 0 R :=
  ⟨fun t ↦ w+(R:ℂ)*t,⟨h,fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id),
    fun _ _ ↦ rfl⟩,by simp⟩

public lemma through (u : Pullback c w n R g) (l : k ≤ n) :
    Pullback c w k R ((quad c)^[n-k] ∘ g) := by
  refine ⟨u.pos,fun t m ↦ (iterate_entire _ _ _ (mem_univ _)).comp (u.ana _ m),?_⟩
  intro t m
  rw [comp_apply,← iterate_add_apply,Nat.add_sub_of_le l,u.solves _ m]

public lemma omit_origin (u : Pullback c w n R g) (l : 0 < n) :
    0 ∉ g '' disk := by
  rintro ⟨x,h,e⟩
  have d := u.slope h
  rw [e] at d
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have a : mulAt c 0 (j+1) = 0 := by
    rw [NeutralCycle.weight_add c 0 j 1,mulAt_step c 0 0]
    simp [point]
  rw [a,norm_zero,zero_mul] at d
  exact u.pos.ne d

public lemma extend (u : Pullback c w i R g) (l : i ≤ n)
    (p : (quad c)^[n-i] z = g 0) (q : ∀ k < n-i, critical k c ∉ g '' disk) :
    Inverse c w z n R := by
  obtain ⟨f,a,b,e⟩ := ReturnJet.regular_lift u.ana q le_rfl p
  refine ⟨f,⟨u.pos,a,fun x m ↦ ?_⟩,b⟩
  rw [← Nat.add_sub_of_le l,iterate_add_apply,e _ m,u.solves _ m]

@[expose] public def restrict (g : ℂ → ℂ) (d : ℝ) := fun t ↦ g ((d:ℂ)*t)

public lemma inner (p : 0 < d) (v : x ∈ disk) : ‖(d:ℂ)*x‖ < d := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp v)

public lemma narrow (u : Pullback c w i R g) (p : 0 < d) (q : d < 1) :
    Pullback c w i (R*d) (restrict g d) := by
  have e (x) (m : x ∈ disk) : (d:ℂ)*x ∈ disk :=
    mem_ball_zero_iff.mpr ((inner p m).trans q)
  refine ⟨mul_pos u.pos p,fun x m ↦ (u.ana _ (e x m)).comp (analyticAt_const.mul analyticAt_id),
    fun x m ↦ ?_⟩
  rw [restrict,u.solves _ (e x m),Complex.ofReal_mul,mul_assoc]

public lemma Inverse.shrink (u : Inverse c w z i R) (p : 0 < d) (q : d < 1) :
    Inverse c w z i (R*d) := by
  obtain ⟨g,a,b⟩ := u
  exact ⟨_,narrow a p q,by simpa [restrict] using b⟩

public lemma Inverse.slope (u : Inverse c w z n R) (l : 0 < n) :
    R ≤ 4*‖z‖*‖mulAt c z n‖ := by
  obtain ⟨g,h,rfl⟩ := u
  have b := (show Sheet g from ⟨h.ana,h.inj⟩).quarter (omit_origin h l)
  rw [dist_zero_right] at b
  exact (h.slope Charts.center_mem).symm.trans_le (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right b (norm_nonneg _))

end
end MandelbrotArea.Periods.Backward
