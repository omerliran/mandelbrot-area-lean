module

public import MandelbrotArea.LocalCubicTargetMatch
public import MandelbrotArea.RimReturnGapRotorError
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
# An almost fixed orbit segment with derivative near one
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

/-- The displacement is small in units of both the last derivative and the
derivative at the start of the segment. No periodic point is assumed. -/
public structure Segment (c : ℂ) (n m k j : ℕ) (R B C : ℝ) : Prop where
  early : k < j
  last : j ≤ n
  short : j-k < m
  left : 2*dist (critical k c) (critical n c) ≤ R
  right : 2*dist (critical j c) (critical n c) ≤ R
  small : ‖dyn c k‖ ≤ C*‖dyn c n‖
  shift : dist (critical k c) (critical j c) ≤ C*‖critical n c‖^2*‖dyn c k‖
  motion : dist (critical k c) (critical j c) ≤ C*‖critical n c‖^2*‖dyn c n‖
  inverse : Backward.Inverse c (critical j c) (critical k c) (j-k) (R/2)
  derivative : B*‖mulAt c (critical k c) (j-k)-1‖ < 1

public theorem Region.segment (h : Region c n i N R A)
    (s : NoShort c (n+1)) (t : Start c (critical n c) m R)
    (v : 0 < m) (z : n+1 ≤ q*m) (p : 0 < N) (b : 1 ≤ B)
    (d : 128*(q:ℝ)^2*(q*(64*B)^2+1) < N) :
    ∃ k j, Segment c n m k j R B (4*(N:ℝ)^4) := by
  obtain ⟨k,u,j,a,l,e,w⟩ := h.pair s t v z p b d
  obtain ⟨_,o,t₁⟩ := h.close u
  obtain ⟨y,r,t₂⟩ := h.close a
  have f : dist (critical k c) (critical j c) ≤ 2*((N:ℝ)^4*‖critical n c‖^2*‖dyn c i‖) := by
    rw [← h.width]
    linarith only [t₁,t₂,dist_triangle_right (critical k c) (critical j c) (critical i c)]
  have x := (h.range u).1
  have g := (h.range u).2
  refine ⟨k,j,l,y.trans h.time,e,o,r,?_,?_,?_,h.inverse t a l e,multiplier l w⟩
  · linarith only [g,mul_le_mul_of_nonneg_left h.bound (show 0 ≤ (N:ℝ)^4 by positivity),
      mul_nonneg (show 0 ≤ (N:ℝ)^4 by positivity) (norm_nonneg (dyn c n))]
  · linarith only [f,mul_le_mul_of_nonneg_left x
      (show 0 ≤ (N:ℝ)^4*‖critical n c‖^2 by positivity)]
  linarith only [f,mul_le_mul_of_nonneg_left h.bound
    (show 0 ≤ (N:ℝ)^4*‖critical n c‖^2 by positivity),
    dist_nonneg (x:=critical k c) (y:=critical j c)]

/-- The radius can be arbitrarily small. The scale factor depends only on
the time fraction and the requested accuracy of the complex derivative. -/
public theorem period (q : ℕ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      NoShort c (n+1) → 0 < R → R ≤ ‖critical n c‖ → 0 < m → n+1 ≤ q*m →
      Start c (critical n c) m R → C*‖critical n c‖*‖dyn c (n+1)‖ ≤ R →
      ∃ k j, Segment c n m k j R B C := by
  obtain ⟨N,p,d⟩ := choose_scale q B
  have e : (1:ℝ) ≤ (N:ℝ)^4 := one_le_pow₀ (by exact_mod_cast p)
  refine ⟨4*(N:ℝ)^4,by linarith only [e],?_⟩
  intro c n m R s r t u a f l
  obtain ⟨i,A,h⟩ := region s r t p (by linarith only [r,l])
  exact h.segment s f u a p b d

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
