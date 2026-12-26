module

public import MandelbrotArea.PrimaryMotionNear
public import MandelbrotArea.PrimaryMotionMove
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Closing pushes on short segments
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

/-- A push may be fixed in advance at one parameter. In a neighborhood
there are pushes varying continuously along each segment, with a common
compact support inside the original disk. -/
public theorem Pocket.motion (u : Pocket m x D) (v : Push m x D P) :
    ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ᶠ y in 𝓝 x, ∃ R : I → ℂ ≃ₜ ℂ,
      Motion R ∧ R 0 = P ∧ (∀ t, R t ((quad (travel x y t))^[m+1] 0) = 0) ∧
      (∀ t, ∀ z ∉ K, R t z = z) ∧
      ∀ i, 0 < i → i ≤ m → ∀ t, (quad (travel x y t))^[i] 0 ∉ K := by
  obtain ⟨A,k,l,q⟩ := v.support
  obtain ⟨r,p,z⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (u.round.opened.mem_nhds u.value)
  let K := A ∪ closedBall ((quad x)^[m+1] 0) r
  have compact : IsCompact K := k.union (isCompact_closedBall _ _)
  have sub : K ⊆ D := union_subset l z
  refine ⟨K,compact,sub,?_⟩
  have e := (label_cont (m+1)).continuousAt (x := x) |>.preimage_mem_nhds
    (ball_mem_nhds _ p)
  filter_upwards [travel_near e, away_on_travel compact.isClosed
    (fun i p' l' t => u.avoids i p' l' (sub t))] with y near avoid
  let β := fun t => (quad (travel x y t))^[m+1] 0
  have start : β 0 = (quad x)^[m+1] 0 := by simp only [β,travel_start]
  have c : Continuous β := (label_cont (m+1)).comp (travel_cont x y)
  obtain ⟨B,w,b₀,d,fix⟩ := one_motion p c (fun t => by rw [start]; exact near t)
  let R := fun t => (B t).symm.trans P
  have w' : Motion R := by
    refine ⟨P.continuous.comp w.back,?_⟩
    exact w.direct.comp (continuous_fst.prodMk (P.symm.continuous.comp continuous_snd))
  refine ⟨R,w',?_,?_,?_,avoid⟩
  · ext z
    simp [R,b₀]
  · intro t
    change P ((B t).symm (β t)) = 0
    rw [← d t,(B t).symm_apply_apply,start,v.value]
  intro t z g
  have a := fix t z (by rw [start]; exact fun w => g (Or.inr w))
  change P ((B t).symm z) = z
  rw [(B t).symm_apply_eq.mpr a.symm,q z (fun e => g (Or.inl e))]

public theorem cycle_of_support
    (d : ∀ {i j : ℕ}, i ≤ m → j ≤ m → (quad x)^[i] 0 = (quad x)^[j] 0 → i = j)
    (v : P ((quad x)^[m+1] 0) = 0)
    (q : ∀ z ∉ K, P z = z) (u : ∀ i, 0 < i → i ≤ m → (quad x)^[i] 0 ∉ K) :
    Cycles m x P := by
  refine ⟨d,?_⟩
  intro i p
  rw [← iterate_succ_apply' (quad x)]
  rcases p.eq_or_lt with rfl|b'
  · rw [Nat.mod_self,v,iterate_zero_apply]
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ b')]
  exact q _ (u _ (Nat.succ_pos i) b')

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
