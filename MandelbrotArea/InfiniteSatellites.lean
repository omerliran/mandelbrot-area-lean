module

public import MandelbrotArea.SatelliteChoice
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Uncountably many limits of genuine satellite attachments

Any prescribed sequence of lower bounds for the successive
denominators is allowed. Each point of any countable set is
excluded at one step, by the quantitative tail estimate.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

@[expose] public def Fast (L : ℕ → ℕ) (c : ℂ) : Prop :=
  ∃ V r, Chain V r ∧ Lands V c ∧ ∀ n, ∃ k > L n,
    Child (V n) (V (n+1)) (unitAngle k) k ∧ dist (unitAngle k) 1 ≤ r n/4

public theorem fast_avoids (L : ℕ → ℕ) (x : ℕ → ℂ) (P : Node) :
    ∃ c, Fast L c ∧ (∀ n, c ≠ x n) ∧ dist c (rootPoint P.U) ≤ reach P.U P.r := by
  let W : ℕ → Node := Nat.rec P fun n Q ↦ Classical.choose (Q.next (L n) (x n))
  have a (n : ℕ) : (W n).Next (L n) (x n) (W (n+1)) :=
    Classical.choose_spec ((W n).next (L n) (x n))
  let V := fun n ↦ (W n).U
  let r := fun n ↦ (W n).r
  have t : Chain V r := fun n ↦ (a n).step
  obtain ⟨c,h⟩ := t.converges
  refine ⟨c,⟨V,r,t,h,fun n ↦ (a n).1⟩,?_,t.tail h 0⟩
  intro n e
  have l := t.tail h (n+1)
  rw [e] at l
  exact (a n).2.not_ge l

public theorem fast_near (L : ℕ → ℕ) (P : Node) {r : ℝ} (hr : 0 < r) :
    ¬ {c | Fast L c ∧ dist c (rootPoint P.U) < r}.Countable := by
  have v := P.arc.regular
  let s := r/(2*speed P.U 1)
  let Q : Node := ⟨P.U,min s P.r,P.arc.smaller
    (lt_min (div_pos hr (mul_pos two_pos v)) P.arc.pos) (min_le_right _ _)⟩
  have w : reach Q.U Q.r < r := by
    change min s P.r * speed P.U 1 < r
    have y : s*(2*speed P.U 1) = r := div_mul_cancel₀ _ (mul_pos two_pos v).ne'
    linarith [mul_le_mul_of_nonneg_right (min_le_left s P.r) v.le]
  intro b
  obtain ⟨x,u⟩ := (b.insert 0).exists_eq_range (insert_nonempty _ _)
  obtain ⟨c,d,e,l⟩ := fast_avoids L x Q
  have y : c ∈ range x := u ▸ mem_insert_of_mem 0 ⟨d,l.trans_lt w⟩
  obtain ⟨n,a⟩ := y
  exact e n a.symm

public theorem fast_uncountable (L : ℕ → ℕ) : ¬ {c | Fast L c}.Countable := by
  obtain ⟨P⟩ := Node.first
  exact fun h ↦ fast_near L P one_pos (h.mono fun _ t ↦ t.1)

public theorem fast_null (L : ℕ → ℕ) : volume {c | Fast L c} = 0 := by
  apply measure_mono_null _ chain_null
  rintro _ ⟨V,r,h,l,_⟩
  exact ⟨V,r,h,l⟩

public theorem Fast.exceptional {L : ℕ → ℕ} {c : ℂ} (h : Fast L c) :
    c ∈ Periods.exceptional := by
  obtain ⟨_,_,a,t,_⟩ := h
  exact a.exceptional t

end NeutralCycle

end
end MandelbrotArea.Periods
