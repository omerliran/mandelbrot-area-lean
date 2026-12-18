module

public import MandelbrotArea.FatouRecurrent
public import MandelbrotArea.FiniteEscape
public import MandelbrotArea.RadialSumBarrier
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite tests against neutral cycles for long quadratic-like returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

variable {τ : ℕ → ℝ}

/-- A continuous defect measured on the dynamical disk of radius two.
It vanishes precisely at a neutral periodic point. -/
@[expose] public def defect (q : ℕ) (c z : ℂ) :=
  dist (point c z q) z + |‖mulAt c z q‖ - 1|

public lemma cont_defect (q : ℕ) :
    Continuous (fun w : ℂ × ℂ ↦ defect q w.1 w.2) :=
  ((point_continuous q).dist continuous_snd).add
    (((weight_continuous q).norm.sub continuous_const).abs)

public lemma zero_defect (q : ℕ) (c z : ℂ) :
    defect q c z = 0 ↔ point c z q = z ∧ ‖mulAt c z q‖ = 1 := by
  rw [defect,add_eq_zero_iff_of_nonneg dist_nonneg (abs_nonneg _),
    dist_eq_zero,abs_eq_zero,sub_eq_zero]

@[expose] public def Margin (c : ℂ) (τ : ℕ → ℝ) (m : ℕ) :=
  ∀ q, 0 < q → q ≤ m → ∀ z ∈ closedBall (0:ℂ) 2, τ q ≤ defect q c z

public lemma margin_exists (u : Repelling c) :
    ∃ τ : ℕ → ℝ, (∀ q, 0 < τ q) ∧ ∀ m, Margin c τ m := by
  have h (q : ℕ) : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ closedBall (0:ℂ) 2,
      0 < q → t ≤ defect q c z := by
    by_cases f : 0 < q
    · have j : Continuous (defect q c) :=
        (cont_defect q).comp (continuous_const.prodMk continuous_id)
      obtain ⟨y,_,r⟩ := (isCompact_closedBall (0:ℂ) 2).exists_isMinOn
        ⟨0,mem_closedBall_self (by norm_num)⟩ j.continuousOn
      refine ⟨defect q c y,?_,fun z t _ ↦ r t⟩
      apply lt_of_le_of_ne (add_nonneg dist_nonneg (abs_nonneg _))
      intro v
      obtain ⟨k,l⟩ := (zero_defect q c y).mp v.symm
      exact (u q f y ((state c y q).1.trans k)).ne l.symm
    exact ⟨1,one_pos,fun _ _ v ↦ (f v).elim⟩
  choose τ e d using h
  exact ⟨τ,e,fun _ q p _ z b ↦ d q z b p⟩

public theorem away (a : c ∈ M) (v : ∀ q, 0 < τ q) (b : ∀ m, Margin c τ m) :
    c ∉ neutral := by
  intro t
  obtain ⟨n,e⟩ := mem_iUnion.mp t
  obtain ⟨z,u,w⟩ := e
  have j := b _ _ (Nat.succ_pos n) le_rfl z (mem_closedBall_zero_iff.mpr
    (RadialSum.periodic_bound a (Nat.succ_pos n) u))
  rw [(zero_defect _ _ _).mpr ⟨(state _ _ _).1.symm.trans u,w⟩] at j
  exact (v _).not_ge j

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
