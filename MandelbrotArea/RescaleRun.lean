module

public import MandelbrotArea.RescaleBlock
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
import Mathlib.Analysis.Complex.Liouville

/-!
# Control of a bounded number of repetitions of the shorter return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- Dilation of a disk after k repetitions if the shorter derivative is at most A. -/
@[expose] public def dilation (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 81*A*(dilation A k)^2

namespace dilation
public lemma large (a : 1 ≤ A) (k : ℕ) : 1 ≤ dilation A k := by
  induction k with
  | zero => simp [dilation]
  | succ k ih =>
    rw [dilation]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [a]) (one_le_pow₀ ih)

public lemma mono (a : 1 ≤ A) : Monotone (dilation A) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [dilation]
  have h := large a k
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (dilation A k)),
    h,sq_nonneg (dilation A k - 1)]

public lemma exact (A : ℝ) (k : ℕ) : 81*A*dilation A k = (81*A)^(2^k) := by
  induction k with
  | zero => simp [dilation]
  | succ k ih =>
    rw [dilation,pow_succ (2:ℕ),pow_mul,← ih]
    ring

public lemma below (a : 1 ≤ A) (b : 4*(81*A)^(2^k) ≤ B^2) :
    8*dilation A k < 2*B^2 := by
  rw [← exact] at b
  have h := large a k
  linarith only [b,h,mul_le_mul_of_nonneg_right a (zero_le_one.trans h)]

end dilation

namespace Two
variable (h : Two c w n B i j l)
include h

public lemma repeat_le (a : 1 ≤ A) (e : ‖dyn c (l+1)‖ ≤ A)
    (b : 8*dilation A k < 2*B^2) (t : dist x c ≤ sqsize c w j) :
    dist ((quad c)^[k*(l+1)] x) c ≤ dilation A k * sqsize c w j := by
  induction k with
  | zero => simpa [dilation] using t
  | succ k ih =>
    have g : 8*dilation A k < 2*B^2 := by
      linarith only [b,dilation.mono a (Nat.le_succ k)]
    rw [Nat.succ_mul,Nat.add_comm,iterate_add_apply,dilation]
    exact h.block e (dilation.large a k) g (ih g)

public lemma ending (a : 1 ≤ A) (e : ‖dyn c (l+1)‖ ≤ A)
    (b : 8*dilation A k < 2*B^2) :
    ‖dyn c (k*(l+1)+l)‖ * sqsize c w j ≤ 9*dilation A k * ‖critical l c‖ := by
  have o := h.radius_pos
  have y := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le o
    (((iterate_entire c (k*(l+1)+l)).mono (subset_univ _)).differentiableOn.diffContOnCl)
    (fun x m ↦ show ‖(quad c)^[k*(l+1)+l] x‖ ≤ 9*dilation A k * ‖critical l c‖ from by
      rw [Nat.add_comm,iterate_add_apply]
      exact h.control (dilation.large a k) b (h.repeat_le a e b (mem_sphere.mp m).le))
  rw [(state c c _).2.deriv] at y
  exact (le_div_iff₀ o).mp y

public lemma near : ∃ x, (quad c)^[gap i j] x = 0 ∧ dist x c < sqsize c w j := by
  obtain ⟨x,z,k⟩ := h.step.scale.zero
  refine ⟨x,z,?_⟩
  have m := dist_nonneg (x:=x) (y:=c)
  linarith only [k,h.step.increase h.size,mul_le_mul_of_nonneg_right h.size m,m]

end Two

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
