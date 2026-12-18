module

public import MandelbrotArea.SurgeryFlowPeriod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A forward invariant disk near maximal conformal radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Capture

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public structure Large (c p : ℂ) (n : ℕ) (g : ℂ → ℂ) (U : Set ℂ) : Prop extends
    BasinDisk c p n g U where
  phase : ReturnJet.Phase c p n
  bound : ∀ f V, BasinDisk c p n f V → ‖deriv f 0‖ ≤ 2*‖deriv g 0‖

public theorem large (s : ReturnJet.Phase c p n) : ∃ g U, Large c p n g U := by
  obtain ⟨g,U,d⟩ := s.initial
  by_contra! h
  have k (f) (V) (a : BasinDisk c p n f V) :
      ∃ y W, BasinDisk c p n y W ∧ 2*‖deriv f 0‖ < ‖deriv y 0‖ := by
    by_contra! t
    exact h f V ⟨a,s,t⟩
  have b (i : ℕ) (f) (V) (a : BasinDisk c p n f V) :
      2^i*‖deriv f 0‖ ≤ 2*‖p‖+2 := by
    induction i generalizing f V with
    | zero => simpa using a.bound s.cycle.mem
    | succ i ih =>
      obtain ⟨y,W,e,t⟩ := k _ _ a
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left t.le (by positivity)).trans (ih _ _ e)
  obtain ⟨i,t⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
    (eventually_gt_atTop ((2*‖p‖+2)/‖deriv g 0‖))).exists
  exact (b i g U d).not_gt ((div_lt_iff₀ d.pos).mp t)

public lemma fixed (s : ReturnJet.Phase c p n) (k : ℕ) :
    (quad c)^[(n+1)*k] p = p := by
  rw [iterate_mul]
  exact (show IsFixedPt ((quad c)^[n+1]) p from s.cycle.fix).iterate k

public lemma weight (s : ReturnJet.Phase c p n) (k : ℕ) :
    mulAt c p ((n+1)*k) = mulAt c p (n+1)^k := by
  induction k with
  | zero => rw [mul_zero,pow_zero]; rfl
  | succ k ih =>
    rw [Nat.mul_succ,NeutralCycle.weight_add,point,s.cycle.fix,ih,pow_succ]

end Capture

end
end MandelbrotArea.Periods.Surgery
