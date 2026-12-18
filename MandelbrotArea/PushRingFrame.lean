module

public import MandelbrotArea.PushRingNorm
public import MandelbrotArea.PushRingRemainder
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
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
# Control of Lagrange coefficients for arbitrary arguments in prescribed annuli
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

public structure Frame (c : ℂ) (k : ℕ) (r : ℝ) (v : ℕ → ℂ) : Prop where
  pos : 0 < r
  lower : ∀ i ∈ indices k, (i:ℝ)^3*r ≤ dist (v i) c
  upper : ∀ i ∈ indices k, dist (v i) c ≤ (i:ℝ)^2*(i+1)*r

public lemma ip (l : i ∈ indices k) : (1:ℝ) ≤ i := by exact_mod_cast (mem.mp l).1

public lemma cube_le (l : i ∈ indices k) :
    (i:ℝ)^2*(i+1) ≤ 2*(k:ℝ)^3 := by
  have e : (i:ℝ) ≤ k := by exact_mod_cast (mem.mp l).2
  linarith only [mul_le_mul_of_nonneg_left (ip l) (sq_nonneg (i:ℝ)),
    pow_le_pow_left₀ (by positivity) e 3]

variable {v : ℕ → ℂ}

namespace Frame

variable (h : Frame c k r v)
include h

public lemma comparison (a : i ∈ indices k) (b : j ∈ indices k) (d : i < j) :
    (j:ℝ)^2 * dist (v i) c ≤ (i:ℝ)^2 * dist (v j) c := by
  have q : (i:ℝ)+1 ≤ j := by exact_mod_cast d
  have p := h.pos
  linarith only [mul_le_mul_of_nonneg_left (h.upper i a) (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_left (h.lower j b) (sq_nonneg (i:ℝ)),
    mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (i:ℝ)^2*(j:ℝ)^2*r)]

public lemma growing (a : i ∈ indices k) (b : j ∈ indices k) (d : i < j) :
    dist (v i) c < dist (v j) c := by
  have q : (i:ℝ)+1 ≤ j := by exact_mod_cast d
  have f : (i:ℝ)^2 < (j:ℝ)^2 := by nlinarith
  apply (h.upper _ a).trans_lt
  apply lt_of_lt_of_le _ (h.lower j b)
  apply mul_lt_mul_of_pos_right _ h.pos
  rw [show (j:ℝ)^3 = (j:ℝ)^2*j by ring]
  exact (mul_lt_mul_of_pos_right f (by positivity : (0:ℝ) < i+1)).trans_le
    (mul_le_mul_of_nonneg_left q (sq_nonneg _))

public lemma injective : Set.InjOn v (indices k) := by
  intro i a j b e
  rcases lt_trichotomy i j with d|d|d
  · exact False.elim ((h.growing a b d).ne (congrArg (fun x ↦ dist x c) e))
  · exact d
  exact False.elim ((h.growing b a d).ne (congrArg (fun x ↦ dist x c) e.symm))

public theorem stable (a : i ∈ indices k) :
    ‖coeff (indices k) v c i‖ ≤ 2 := by
  apply coeff_bound a
  intro j t
  obtain ⟨w,b⟩ := Finset.mem_erase.mp t
  rcases w.lt_or_gt with q|q
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast q.le))]
    linarith only [h.comparison b a q,mul_le_mul_of_nonneg_left (dist_triangle (v i) (v j) c)
      (sq_nonneg (j:ℝ))]
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast q.le)),dist_comm (v i) (v j)]
  linarith only [h.comparison a b q,mul_le_mul_of_nonneg_left (dist_triangle (v j) (v i) c)
    (sq_nonneg (j:ℝ))]

end Frame

end Rings

end
end MandelbrotArea.Periods.Pushforward
