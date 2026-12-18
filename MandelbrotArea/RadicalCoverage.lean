module

public import MandelbrotArea.RadicalEndpoints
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

/-!
# A uniform coverage constant from Taylor signs at one point
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

public theorem slope_bound (w : Row c (n+1))
    (p : positiveJet (adjusted w.record.root (n+1)) 0) :
    (w.record.root-c)*deriv (height (n+1)) w.record.root ≤ 128 := by
  have v := w.record.leg.lt
  have g := origin w
  rw [Nat.add_sub_cancel] at g
  refine (le_of_tendsto ((at_root w.record.hit).const_mul (w.record.root-c)) ?_).trans g
  filter_upwards [Ioo_mem_nhdsLT v] with t b
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr b.2),mul_comm _ (w.record.root-t)]
  exact compare_phase w.record.hit p b.1 b.2

public theorem estimate (w : Row c q) (p : positiveJet (adjusted w.record.root q) 0) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ 65536 := by
  cases q with
  | zero => exact False.elim (Nat.not_lt_zero _ w.pos)
  | succ n =>
    obtain ⟨U,a,_,u⟩ := w.record.hit.component c
    have e := slope_bound w p
    have y : 0 < deriv (height (n+1)) w.record.root := by
      rw [w.record.hit.slope.deriv];exact w.record.hit.positive
    refine ⟨U,a,u.trans_le ?_⟩
    have g := pow_le_pow_left₀
      (mul_nonneg (show 0 ≤ (2:ℝ) by norm_num) (mul_nonneg
        (sub_nonneg.mpr w.record.leg.lt.le) y.le))
      (by linarith only [e] : 2*((w.record.root-c)*deriv (height (n+1)) w.record.root) ≤ 256) 2
    norm_num at g
    exact g

public theorem coverage (p : ∃ᶠ q in atTop, ∃ w : Row c q,
    positiveJet (adjusted w.record.root q) 0) : (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨f,m,h⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp p)
  choose U b y using fun i ↦ estimate (h i).choose (h i).choose_spec
  have j : Injective U := fun i k e ↦ m.injective
    ((b i).symm.trans ((congrArg period e).trans (b k)))
  exact ⟨(h 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K:=65536) (by norm_num) fun i ↦
      (y i).trans (le_mul_of_one_le_right (by norm_num) (by simp))⟩

public theorem obstruction (h : ¬Ample (c:ℂ)) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ m, iteratedDeriv m (adjusted w.record.root q) 0 < 0 := by
  have g := not_frequently.mp (fun p ↦ h (coverage p).2)
  filter_upwards [g] with q e
  intro w
  by_contra! k
  exact e ⟨w,k⟩

end Radical

end
end MandelbrotArea.Rigidity.Segment
