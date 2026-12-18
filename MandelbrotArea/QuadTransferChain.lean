module

public import MandelbrotArea.RescalePowerModel
public import MandelbrotArea.Transfer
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

/-!
# A finite chain of double poles for the rescaled parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

/-- The simple residues accompanying a double pole at each earlier iterate.
The final residue is prescribed by the factor Pₙ in Dₙ Pₙ. -/
public structure Chain (c : ℂ) (n : ℕ) (b : ℕ → ℂ) : Prop where
  regular : dyn c (n+1) ≠ 0
  last : b n = 1 / critical n c
  step : ∀ i < n, b i = 2 * critical i c * b (i+1) + 1 / critical i c

@[expose] public def mass (b : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), b i

@[expose] public def bend (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, dyn c i / critical i c

public lemma regular_deriv (h : dyn c (n+1) ≠ 0) (l : i ≤ n+1) :
    dyn c i ≠ 0 :=
  earlier_nonzero (c:=c) (p:=c) h i l

public lemma regular_point (h : dyn c (n+1) ≠ 0) (l : i ≤ n) :
    critical i c ≠ 0 := by
  rw [critical_eq]
  exact point_nonzero (c:=c) (p:=c) h i (Nat.lt_succ_of_le l)

public theorem construct (h : dyn c (n+1) ≠ 0) : ∃ b, Chain c n b := by
  let t := dyn c n / critical n c + bend c n
  refine ⟨fun i ↦ (t - bend c i) / dyn c i,h,?_,?_⟩
  · dsimp only [t]
    rw [add_sub_cancel_right]
    have r := regular_deriv h (show n ≤ n+1 by omega)
    have v := regular_point h le_rfl
    field_simp
  · intro i hi
    have r := regular_deriv h (show i ≤ n+1 by omega)
    have v := regular_point h hi.le
    rw [dyn_succ,bend,bend,Finset.sum_range_succ]
    field_simp
    ring

namespace Chain
variable (h : Chain c n b)
include h

public lemma partial_sum (l : i ≤ n) :
    dyn c i * b i + bend c i = b 0 := by
  induction i with
  | zero => simp [dyn,orbit,bend]
  | succ i ih =>
    have y := ih (by omega)
    rw [h.step i l] at y
    rw [dyn_succ,show bend c (i+1) = bend c i + dyn c i / critical i c from
      Finset.sum_range_succ _ _]
    rw [← y]
    ring

public lemma first :
    b 0 = dyn c n / critical n c + bend c n := by
  rw [← h.partial_sum le_rfl,h.last]
  ring

end Chain

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
