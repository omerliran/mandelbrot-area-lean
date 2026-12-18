module

public import MandelbrotArea.PerturbDeepCopy
public import MandelbrotArea.InverseDomain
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
# Every arithmetic progression of multiples returns close to zero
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

public lemma iterate_origin (x : ℂ) (n : ℕ) :
    (quad x)^[n+1] 0 = critical n x := by
  rw [iterate_succ_apply,critical_eq,show quad x 0 = x by simp [quad]]

public lemma origin_small (t : x ∈ M) (n : ℕ) : ‖(quad x)^[n] 0‖ ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n => rw [iterate_origin];exact critical_bound t n

public lemma plain_confined (h : x ∈ M) : Confined plain x 0 := by
  refine ⟨plain_small,(show ‖x‖ ≤ 2 from critical_bound h 0).trans (by norm_num),fun n ↦ ?_⟩
  exact (origin_small h n).trans (by norm_num)

public lemma core_plain (x : ℂ) (n : ℕ) :
    deriv (coreMap plain x n) 0 = dyn x n := by
  change deriv (((quad x)^[n]) ∘ (fun z ↦ z+x)) 0 = (orbit x x n).2
  simpa using ((state x x n).2.comp_of_eq (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).add_const x) (by simp)).deriv

public lemma Deep.mem (h : Deep x n K R) : x ∈ M := by
  by_contra z
  obtain ⟨i,t⟩ := eventually_atTop.mp ((escape_large z).eventually
    (eventually_gt_atTop (K*‖(quad x)^[n+1] 0‖)))
  have y := h.multiples (i+1)
  rw [Nat.mul_succ,← Nat.add_assoc,iterate_origin] at y
  exact (t _ (by nlinarith)).not_ge y

@[expose] public def Recurs (x : ℂ) :=
  ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ i : ℕ, 0 < i ∧ ‖(quad x)^[q*i] 0‖ < ε

public lemma ArbitrarilyDeep.recurs (h : ArbitrarilyDeep x) : Recurs x := by
  obtain ⟨K,u,t⟩ := h
  intro q p ε v
  let L := max 1 (2*K/ε)
  obtain ⟨n,m⟩ := (t L (le_max_left _ _)).exists
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  rw [Nat.mul_comm]
  have a : L*‖(quad x)^[n+1] 0‖ < 2 :=
    (m.earlier 1 Nat.one_pos m.first).trans_le (origin_small m.mem 1)
  have y := (mul_le_mul_of_nonneg_right (le_max_right 1 (2*K/ε)) m.pos.le).trans_lt a
  rw [div_mul_eq_mul_div,div_lt_iff₀ v] at y
  exact (m.multiples q).trans_lt (by linarith only [y])

public lemma Recurs.multiple {q' : ℕ} (h : Recurs x) (p : 0 < q') (u : 0 < ε) :
    ∃ j : ℕ, ‖((quad x)^[q'])^[j+1] 0‖ < ε := by
  obtain ⟨i,a,b⟩ := h q' p ε u
  cases i with
  | zero => omega
  | succ i => exact ⟨i,by rwa [← iterate_mul]⟩

end
end MandelbrotArea.Periods.Perturbation
