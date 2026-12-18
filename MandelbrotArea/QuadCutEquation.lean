module

public import MandelbrotArea.QuadCutMatch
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The finite transfer equation after removal of the double poles
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
namespace Cutoff

@[expose] public def adjusted (c : ℂ) (n : ℕ) (r : ℝ) (b : ℕ → ℂ) (z : ℂ) :=
  form c n b z - start c n r z - ∑ i ∈ Finset.range n, principal c n i r z

@[expose] public def residual (c : ℂ) (n : ℕ) (r : ℝ) (z : ℂ) :=
  defect (critical n c) z - start c n r z + principal c n n r z

public lemma avoids_value (c w : ℂ) : ∀ᵐ z : ℂ ∂volume, quad c z ≠ w := by
  obtain ⟨x,k⟩ := IsAlgClosed.exists_pow_nat_eq (w-c) (by decide : 0 < (2:ℕ))
  filter_upwards [Pushforward.ae_different x,Pushforward.ae_different (-x)] with z p q
  intro e
  rw [quad,← eq_sub_iff_add_eq,← k] at e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).elim p q

namespace Tube
variable (h : Tube c n r R B)
include h

omit h in
public theorem equation_to (h₀ : Tube c q r R B) (en : n ≤ q) (g : Chain c n b) :
    Pushforward.Sends c (adjusted c n r b)
      (fun z ↦ adjusted c n r b z - residual c n r z -
        mass b n * (1/(z-c)-1/z)) := by
  have m : ∀ᵐ z : ℂ ∂volume, ∀ i, quad c z ≠ critical i c :=
    ae_all_iff.mpr fun _ ↦ avoids_value _ _
  filter_upwards [m,Pushforward.ae_different 0,avoids_value c 0] with z a p q
  have e := h₀.match_sum_to en z
  rw [Finset.sum_add_distrib] at e
  unfold adjusted residual
  linear_combination g.transport p q (a n) (fun i _ ↦ a (i+1)) - e

public theorem equation (g : Chain c n b) :
    Pushforward.Sends c (adjusted c n r b)
      (fun z ↦ adjusted c n r b z - residual c n r z -
        mass b n * (1/(z-c)-1/z)) :=
  h.equation_to le_rfl g

public theorem stationary (g : Chain c n b) (v : deriv (model n) c = 0) :
    Pushforward.Sends c (adjusted c n r b)
      (fun z ↦ adjusted c n r b z - residual c n r z) := by
  simpa only [g.stationary.mp v,zero_mul,sub_zero] using h.equation g

omit h in
public lemma outside_to (h₀ : Tube c q r R B) (en : n ≤ q) (p : r < ‖z‖) (q : ‖z‖ < 500*B) (b : ℕ → ℂ) :
    adjusted c n r b z = form c n b z := by
  have s : quad c z ∉ patch c 0 r := by
    rw [initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact not_le.mpr (pow_lt_pow_left₀ p h₀.pos.le (by decide))
  have v : (∑ i ∈ Finset.range n, principal c n i r z) = 0 :=
    Finset.sum_eq_zero (fun i l ↦ absent
      (fun m ↦ q.not_ge (h₀.avoids ((Finset.mem_range.mp l).trans_le en) m)) _)
  rw [adjusted,start,absent s,mul_zero,sub_zero,v,sub_zero]

public lemma outside (p : r < ‖z‖) (q : ‖z‖ < 500*B) (b : ℕ → ℂ) :
    adjusted c n r b z = form c n b z :=
  h.outside_to le_rfl p q b

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
