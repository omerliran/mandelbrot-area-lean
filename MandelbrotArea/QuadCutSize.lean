module

public import MandelbrotArea.QuadCutPatches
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

/-!
# Inner and outer radii of the matched neighborhoods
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

public lemma forward (l : i ≤ n) :
    (quad c)^[n-i] (critical i c) = critical n c := by
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,critical_eq]

namespace Tube
variable (h : Tube c n r R B)
include h

public lemma regular (l : i ≤ n) : dyn c i ≠ 0 := by
  have h₀ : 0 < ‖dyn c n‖ :=
    pos_of_mul_pos_right (h.land.width.trans_eq h.land.size.symm) h.land.radius.le
  exact earlier_nonzero (c:=c) (p:=c) (norm_pos_iff.mp h₀) _ l

public lemma inner (l : i ≤ n) :
    ball (critical i c) (r^2 * ‖dyn c i‖ / 4) ⊆ patch c i r := by
  have a := koebe_quarter' ((iterate_entire c i).mono (subset_univ (ball c (r^2))))
    ((h.inj l).mono ball_subset_closedBall)
  rw [(state _ _ _).2.deriv,← critical_eq] at a
  exact a.trans (image_mono ball_subset_closedBall)

public lemma mark (l : i ≤ n) : patch c i r ∈ 𝓝 (critical i c) :=
  mem_of_superset (ball_mem_nhds _ (by
    have a := norm_pos_iff.mpr (h.regular l)
    have p := h.pos
    positivity)) (h.inner l)

omit h in
public lemma tail_regular_to (h₀ : Tube c q r R B) (en : n ≤ q) (l : i ≤ n) : deriv ((quad c)^[n-i]) (critical i c) ≠ 0 := by
  have a := h₀.inner (l.trans en)
  exact ((h₀.suffix_to en l).mono a).deriv_ne_zero isOpen_ball
    (mem_ball_self (by
      have m := norm_pos_iff.mpr (h₀.regular (l.trans en))
      have p := h₀.pos
      positivity)) (iterate_entire _ _ _ (mem_univ _))

public lemma tail_regular (l : i ≤ n) : deriv ((quad c)^[n-i]) (critical i c) ≠ 0 :=
  h.tail_regular_to le_rfl l

public lemma outer (l : i ≤ n) : patch c i r ⊆ closedBall (critical i c) (2*r^2*‖dyn c i‖) := by
  rintro _ ⟨y,k,rfl⟩
  have m := physical_growth (z:=y) ((iterate_entire c i).mono (subset_univ _))
    (h.land.injective l) (by linarith only [mem_closedBall.mp k,h.room,h.land.radius])
  rw [(state _ _ _).2.deriv,← critical_eq] at m
  apply mem_closedBall.mpr
  exact m.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mem_closedBall.mp k]) (norm_nonneg _))

end Tube

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
