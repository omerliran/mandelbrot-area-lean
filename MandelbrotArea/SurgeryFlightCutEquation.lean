module

public import MandelbrotArea.SurgeryFlightCutMass
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Exact pushforward and removal of the cutoff away from the patches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightCut

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Cutoff
open FlightWindow
open scoped Classical

variable {q : ℕ} {b b' : ℕ → ℂ} {d θ η ρ : ℝ}

namespace Window
variable (h : Window c q r)
include h

/- The matched sum of QuadCutMatch applies on a clear disk, prefix by prefix. -/
public theorem match_step_to (en : n ≤ q) (l : i < n) (z : ℂ) :
    principal c n i r z + principal c n i r (-z) =
    (2*z)^2 * principal c n (i+1) r (quad c z) := by
  by_cases m : z ∈ patch c i r
  · rw [absent (h.disjoint (l.trans_le en) m),add_zero,branch_step l m]
  by_cases v : -z ∈ patch c i r
  · rw [absent m,zero_add,branch_step l v,show quad c (-z) = quad c z by rw [quad,quad,neg_sq]]
    ring
  have e : quad c z ∉ patch c (i+1) r := by
    rw [Cutoff.next]
    rintro ⟨x,t,g⟩
    rw [quad,quad] at g
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel g) with d | d
    · exact m (d ▸ t)
    · exact v (d ▸ t)
  rw [absent m,absent v,absent e,zero_add,mul_zero]

public theorem match_sum_to (en : n ≤ q) (z : ℂ) :
    start c n r z + start c n r (-z) +
      ∑ i ∈ Finset.range n, (principal c n i r z + principal c n i r (-z)) =
      (2*z)^2 * ((∑ i ∈ Finset.range n, principal c n i r (quad c z)) +
        principal c n n r (quad c z)) := by
  rw [start_step,Finset.sum_congr rfl (fun i l ↦ h.match_step_to en (Finset.mem_range.mp l) z),
    ← Finset.mul_sum,← mul_add,← Finset.sum_range_succ,Finset.sum_range_succ',add_comm]

public theorem equation_to (en : n ≤ q) (g : Chain c n b) :
    Pushforward.Sends c (adjusted c n r b)
      (fun z ↦ adjusted c n r b z - Cutoff.residual c n r z -
        mass b n * (1/(z-c)-1/z)) := by
  have m : ∀ᵐ z : ℂ ∂volume, ∀ i, quad c z ≠ critical i c :=
    ae_all_iff.mpr fun _ ↦ avoids_value _ _
  filter_upwards [m,Pushforward.ae_different 0,avoids_value c 0] with z a p q
  have e := h.match_sum_to en z
  rw [Finset.sum_add_distrib] at e
  unfold adjusted Cutoff.residual
  linear_combination g.transport p q (a n) (fun i _ ↦ a (i+1)) - e

public lemma outside_to (p : r < ‖z‖) (s : ∀ i < n, z ∉ patch c i r) :
    adjusted c n r b z = form c n b z := by
  have a : quad c z ∉ patch c 0 r := by
    rw [Cutoff.initial,mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    exact not_le.mpr (pow_lt_pow_left₀ p h.pos.le (by decide))
  have v : (∑ i ∈ Finset.range n, principal c n i r z) = 0 :=
    Finset.sum_eq_zero (fun i l ↦ absent (s i (Finset.mem_range.mp l)) _)
  rw [adjusted,Cutoff.start,absent a,mul_zero,sub_zero,v,sub_zero]

end Window

end FlightCut

end
end MandelbrotArea.Periods.Surgery
