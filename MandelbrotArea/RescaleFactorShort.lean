module

public import MandelbrotArea.RescaleFactorDivision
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
# The multiple of the enclosed period is small somewhere on the connected set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

/-- X_{j+1} vanishes at a. The visit at i+1 is repeated i+1 steps
after j+1. An exact-depth preimage of zero bounds X_{j+1} somewhere
on S, without a lower bound on the dynamical derivative at i+1. -/
public theorem small (k : IsCompact S) (o : a ∈ solid S) (p : critical j a = 0)
    (u : ∀ x ∈ solid S, ∀ m ≤ i, critical m x ≠ 0)
    (v : Continuous Y) (h : ∀ x ∈ solid S, (quad x)^[i] (Y x) = 0)
    (t : ∀ x ∈ S, ‖critical (j+1+i) x‖ ≤ L*‖critical i x‖) :
    ∃ x ∈ S, ‖critical j x‖^2 ≤ (1+2*L)*dist (Y x) x := by
  obtain ⟨F,d,H,r,l⟩ := remove h (fun x b ↦ u _ b i le_rfl) v
    (analytic h v (fun _ a _ b ↦ u _ a _ b.le)) j
  have m : DiffContOnCl ℂ F (interior (solid S)) :=
    ⟨fun x a ↦ (H x a).differentiableAt.differentiableWithinAt,
      d.mono (closure_minimal interior_subset (Envelope.closed S))⟩
  have e : ∃ x ∈ S, 1 ≤ 2 * ‖F x‖ := by
    by_contra! z
    by_cases b : a ∈ S
    · have q := z a b
      rw [l a o p,norm_one] at q
      norm_num at q
    have g := Envelope.room o k.isClosed b
    have W := Complex.norm_le_of_forall_mem_frontier_norm_le
      ((Envelope.compact k).isBounded.subset interior_subset) m (C:=1/2)
      (fun x w ↦ by
        have V : x ∈ frontier (solid S) := ⟨closure_mono interior_subset w.1,
          fun r ↦ w.2 (by rwa [interior_interior])⟩
        linarith only [z x (Envelope.rim k.isClosed V)]) (subset_closure g)
    rw [l a o p,norm_one] at W
    norm_num at W
  obtain ⟨x,b,G⟩ := e
  have w := Envelope.subset S b
  have A := congrArg norm (r x w)
  simp only [norm_mul,← dist_eq_norm] at A
  rw [dist_comm x] at A
  have Q : dist (critical (j+1) x) (Y x)*‖F x‖ ≤ L*dist (Y x) x := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (u x w i le_rfl))
    rw [← A]
    linarith only [mul_le_mul_of_nonneg_right (t x b) (dist_nonneg (x:=Y x) (y:=x))]
  refine ⟨x,b,?_⟩
  rw [← square_distance]
  linarith only [Q,mul_le_mul_of_nonneg_left G
    (dist_nonneg (x:=critical (j+1) x) (y:=Y x)),dist_triangle (critical (j+1) x) (Y x) x]

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
