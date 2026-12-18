module

public import MandelbrotArea.PushInterval
public import MandelbrotArea.PushPeakCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A coverage condition involving only real visit depths and periods of renormalization
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence Renorm.RealBounds
open Polynomial.Chebyshev

namespace Interval
variable {d : ℝ}

@[expose] public def Rapid (d : ℝ) (q : ℕ) :=
  ∃ (B : ℝ) (k : ℕ), 0 < B ∧ (∀ i, 0 < i → i < q → B ≤ |Q d i|) ∧
    4*(q:ℝ)^4 ≤ (1+B)^k ∧ 2*(2048*11^k*(q:ℝ)^4)^2 * |Q d q| < B

public lemma separated (s : InfiniteReturns d) (l : 0 < n) (h : Rapid d (n+1)) :
    separatedReturn d n := by
  obtain ⟨B,k,p,u,b,t⟩ := h
  have a : clearance d n B := by
    intro i m
    rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
    exact u (i+1) (by omega) (by omega)
  have y := (a 0 l).trans (critical_bound s.exceptional_mem.1 0)
  refine ⟨l,_,_,_,_,peak s.exceptional_mem.1 p y a k,?_,a,?_⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast at b
    linarith only [b]
  rw [expense,crit_Q,Complex.norm_real,Real.norm_eq_abs]
  push_cast at t
  exact t

public theorem find {q : ℕ} (s : Row d q) (l : 1 < q) (h : Rapid d q) :
    ∃ G : ↑components, period G = q ∧ score d G ≤ 16512^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero s.pos.ne'
  have e := s.infinite.infinite
  obtain ⟨G,t,b⟩ := (separated e (by omega : 0 < n) h).find e
  exact ⟨G,t,b.trans (pow_le_pow_left₀ (by positivity) (by linarith [s.multiplier.2]) _)⟩

public theorem ample (h : ∃ᶠ q in atTop, HasLevel d q ∧ Rapid d q) :
    InfiniteReturns d ∧ (d:ℂ) ∈ exceptional ∧ Ample d := by
  have a : UnboundedLevels d := h.mono (fun _ v ↦ v.1)
  obtain ⟨q,v,e⟩ := Nat.exists_strictMono_subsequence
    (frequently_atTop'.mp (h.and_eventually (eventually_gt_atTop 1)))
  choose G p f using fun j ↦ find (show Row d (q j) from ⟨a,Or.inr (e j).1.1⟩)
    (e j).2 (e j).1.2
  have b : Injective G := fun _ _ y ↦
    v.injective ((p _).symm.trans ((congrArg period y).trans (p _)))
  exact ⟨a.infinite,a.infinite.exceptional_mem,
    ample_of_scores G b (by norm_num : (0:ℝ) < 16512^2) fun j ↦
      (f j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

end Interval

end
end MandelbrotArea.Periods.Pushforward
