module

public import MandelbrotArea.RescalePathInjective
public import MandelbrotArea.RimReturnGapSupply
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax

/-!
# The critical value has a univalent neighborhood at each shifted record
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

open Ramified.Landing.FullPull

public lemma clear_at_inverse (p : 0 < R) (a : 4*R ≤ B)
    (u : Backward.Inverse c (critical (n+1) c) c (n+1) (‖dyn c (n+1)‖*B)) :
    ClearDisk c n R := by
  obtain ⟨g,h,E⟩ := u
  have d := h.slope Charts.center_mem
  rw [E] at d
  change ‖dyn c (n+1)‖ * ‖deriv g 0‖ = _ at d
  have o : 0 < ‖dyn c (n+1)‖ := pos_of_mul_pos_left (d.symm ▸ h.pos) (norm_nonneg _)
  have q := mul_left_cancel₀ o.ne' d
  have S : ball c R ⊆ g '' disk := by
    apply Subset.trans _ (koebe_quarter h.ana h.inj)
    rw [E,q]
    exact ball_subset_ball (by linarith only [a])
  have j : InjOn ((quad c)^[n+1]) (ball c R) := by
    intro x b y t w
    obtain ⟨r,m,rfl⟩ := S b
    obtain ⟨s,l,rfl⟩ := S t
    rw [h.solves r m,h.solves s l] at w
    exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.pos.ne') (add_left_cancel w))
  refine ⟨p,?_,?_⟩
  · intro x b y t w
    apply j b t
    rw [iterate_succ_apply',w,iterate_succ_apply']
  intro i l x t w
  have k := j.deriv_ne_zero isOpen_ball t (iterate_entire c (n+1) x (mem_univ _))
  rw [(state _ _ _).2.deriv,Rigidity.precritical_zero (Nat.lt_succ_of_le l) w] at k
  exact k rfl

/-- At a shifted record, the largest central univalent disk is
comparable to the distance to the first precritical point. -/
public theorem clear_at_record (k : 1 ≤ K) (p : 1 ≤ A) :
    ∃ ι : ℝ, 0 < ι ∧ ι ≤ 1 ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ}, NoShort c (n+1) →
      Low c A (n+1) → 0 < d → (∀ y ∈ zeros c n, d ≤ K*dist y c) →
        ClearDisk c n (ι*d) := by
  obtain ⟨η,t,u,a,b⟩ := Gap.fraction p
  let C := 9*(1/η^3)+16
  have l := one_pos.trans_le k
  have y : 0 < C := by unfold C;positivity
  let ι := min 1 (1/(4*K*C))
  have e : 0 < ι := lt_min one_pos (by positivity)
  refine ⟨ι,e,min_le_left _ _,?_⟩
  intro c n d s h o v
  obtain ⟨i,L,r,w,G,z,H,D,_⟩ := Gap.at_record s h (Nat.succ_pos _) p t u a b
  have J := (v z ⟨i,Nat.le_of_lt_succ L,H⟩).trans (mul_le_mul_of_nonneg_left D l.le)
  change d ≤ K*(C*r^2) at J
  apply clear_at_inverse (mul_pos e o) _ G
  have m : ι*(4*K*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left J e.le,mul_le_mul_of_nonneg_right m (sq_nonneg r)]

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
