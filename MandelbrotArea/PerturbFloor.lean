module

public import MandelbrotArea.PerturbRecurs
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A derivative floor from recurrence at the multiples of one period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm

namespace Deep
variable (h : Deep x n K R)
include h

public lemma inverse (a : 0 < L) (t : L+1 ≤ R) :
    ∃ g, Reverse (coreMap plain x n) g ((quad x)^[n+1] 0) (L*‖(quad x)^[n+1] 0‖) := by
  have p := h.pos
  have b : L*‖(quad x)^[n+1] 0‖ ≤ 2 := by
    apply le_trans _ (origin_small h.mem 1)
    exact (mul_le_mul_of_nonneg_right (show L ≤ R by linarith) p.le).trans
      (h.earlier _ Nat.one_pos h.first).le
  have y := plain_confined h.mem
  have v : 0 < L*‖(quad x)^[n+1] 0‖ := by positivity
  have o : ‖track plain x (n+1)‖ + L*‖(quad x)^[n+1] 0‖ ≤ 8 :=
    (add_le_add (origin_small h.mem _) b).trans (by norm_num)
  have m (j : ℕ) (u : 0 < j) (d : j ≤ n) :
      track plain x j ∉ ball (track plain x (n+1)) (L*‖(quad x)^[n+1] 0‖) := by
    intro w
    have g : dist ((quad x)^[j] 0) ((quad x)^[n+1] 0) < L*‖(quad x)^[n+1] 0‖ := mem_ball.mp w
    have f := dist_triangle ((quad x)^[j] 0) ((quad x)^[n+1] 0) 0
    rw [dist_zero_right,dist_zero_right] at f
    linarith only [f,g,h.earlier j u d,mul_le_mul_of_nonneg_right
      (show L+1 ≤ R by linarith) p.le]
  obtain ⟨g,z,f,j⟩ := y.inverse_core v o m
  exact ⟨g,v,y.core_analytic _,z,f,j⟩

public theorem floor (a : Recurs x) (t : 2 ≤ R) :
    1 ≤ 64*‖(quad x)^[n+1] 0‖*‖dyn x n‖ := by
  by_contra! y
  let P := (quad x)^[n+1] 0
  have p : 0 < ‖P‖ := h.pos
  obtain ⟨g,b⟩ := h.inverse (L:=1/2) (by norm_num) (by linarith)
  have d (z) (hz : z ∈ ball (0:ℂ) (2*‖P‖)) :
      (quad x)^[n+1] z ∈ ball P (‖P‖/2) := by
    have m : 4*‖z^2‖*‖deriv (coreMap plain x n) 0‖ < 1/2*‖P‖ := by
      rw [norm_pow,core_plain]
      have q := pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le 2
      calc
        _ ≤ 4*(2*‖P‖)^2*‖dyn x n‖ := by gcongr
        _ < _ := by
          change 64*‖P‖*‖dyn x n‖ < 1 at y
          linarith only [mul_lt_mul_of_pos_right y p,p]
    obtain ⟨w,k,s⟩ := b.image m
    have z' : (quad x)^[n+1] z = w := by
      change (act plain x)^[n+1] z = w
      rw [← core_sq,← s,b.eq w k]
    rw [z',div_eq_inv_mul,← one_div]
    exact k
  have inc : ball P (‖P‖/2) ⊆ ball (0:ℂ) (2*‖P‖) :=
    ball_subset_ball' (by rw [dist_zero_right];linarith)
  obtain ⟨j,u⟩ := a.multiple (Nat.succ_pos n) (by positivity : 0 < ‖P‖/2)
  have e : MapsTo ((quad x)^[n+1]) (ball 0 (2*‖P‖)) (ball 0 (2*‖P‖)) :=
    fun z w ↦ inc (d z w)
  have v := mem_ball.mp (d _ (e.iterate j (mem_ball_self (by positivity))))
  rw [iterate_succ_apply'] at u
  have q := dist_triangle (0:ℂ) (((quad x)^[n+1]) (((quad x)^[n+1])^[j] 0)) P
  rw [dist_zero_left,dist_zero_left] at q
  linarith only [v,u,q]

end Deep

end
end MandelbrotArea.Periods.Perturbation
