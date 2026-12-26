module

public import MandelbrotArea.WindowTransferControl
public import MandelbrotArea.AreaDisks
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
/-!
# Coverage from a fixed finite number of parameter windows
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N K : ℕ} {D E V : Set ℂ} {x y z a c : ℂ} {L δ : ℝ} {P Q : ℂ[X]}

/-- Every zero located by the window counts for exactly this period,
with the normalization used in the area inequality. -/
public lemma to_component {C : ℝ} (e : critical m a = 0)
    (t : ∀ i < m, critical i a ≠ 0) (h : dist c a * ‖centerDerivative a m‖ ≤ C) :
    ∃ H : ↑components, period H = m+1 ∧ (central H).val = a ∧ score c H ≤ C^2 := by
  let b : ↑centers := ⟨a,m,e⟩
  let H := componentOf b
  have s := index_spec b
  have v : index b = m := le_antisymm (le_of_not_gt fun i => s.2 _ i e)
    (le_of_not_gt fun i => t _ i s.1)
  change period H - 1 = m at v
  have f := period_pos H
  have p : period H = m+1 := by omega
  have u : central H = b := center_bijection.1 (central_spec H)
  refine ⟨H,p,by rw [u],?_⟩
  rw [score,jac,u,v]
  exact pow_le_pow_left₀ (mul_nonneg dist_nonneg (norm_nonneg _)) h _

/-- For fixed bounds and initial time, a single finite depth suffices
for the full pointwise coverage conclusion at unbounded periods.
The proof uses only the finite parts of the critical itineraries. -/
public theorem finite_coverage (l : 0 < L) (d : 0 < δ) (u : 0 < k) :
    ∃ N : ℕ, k ≤ N ∧ ∀ c : ℂ,
      (∃ᶠ m : ℕ in atTop, ∃ W, Run m c W L δ k N) → Ample c := by
  obtain ⟨N,C,b,p,t⟩ := Run.control l d u
  refine ⟨N,b,fun c v => ?_⟩
  have z : ∃ᶠ m : ℕ in atTop, ∃ H : ↑components, period H = m+1 ∧ score c H ≤ C^2 := by
    refine frequently_atTop.mpr fun j => ?_
    obtain ⟨m,r,W,h⟩ := frequently_atTop.mp v (j+1)
    obtain ⟨a,_,e,f,g⟩ := t (by omega : 0 < m) h
    obtain ⟨H,q,_,n⟩ := to_component e f g
    exact ⟨m,by omega,H,q,n⟩
  obtain ⟨q,w,e⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp z)
  choose H i s using e
  have h : Injective H := by
    intro a b eq
    have y := (i a).symm.trans ((congrArg period eq).trans (i b))
    exact w.injective (Nat.succ.inj y)
  exact ample_of_scores H h (sq_pos_of_pos p) fun j =>
    (s j).trans (le_mul_of_one_le_right (sq_nonneg C) (by simp))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
