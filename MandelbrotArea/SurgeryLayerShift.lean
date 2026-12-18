module

public import MandelbrotArea.SurgeryLayerRadius
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A linear cost in the displacement inside the common disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


public lemma shift (u : Geometry c n R 4 B) (s : c ∉ attracting)
    (a : 1 ≤ C) (j : i ≤ n) (l : Real.log (((n:ℝ)+1)^3*C) ≤ 4*B)
    (k : A*R = B*d) (v : d ≤ R) (w : dist x c ≤ d) (h : dist x y = d)
    (t : ‖Crowd.outside c n i (2*(4*R)) x‖ ≤ C) :
    ‖Crowd.outside c n i (2*(4*R)) y‖ ≤ Real.exp (264*A) *
      ‖Crowd.outside c n i (2*(4*R)) x‖ := by
  have p := u.positive
  have r : d < 4*R-d := by linarith only [p,v]
  have e := dist_nonneg.trans w
  have q := nonneg_of_mul_nonneg_left (k.ge.trans' (mul_nonneg (zero_le_one.trans u.large) e)) p
  have m : ball x (4*R-d) ⊆ ball c (4*R) := by
    intro z b
    rw [mem_ball]
    linarith only [mem_ball.mp b,w,dist_triangle z x c]
  refine Cluster.shift (e.trans_lt r) (show 0 < fee n 4 B by unfold fee; positivity)
    (u.fee_large a) (fun z _ ↦ outside_analytic _ _ _ _ z)
    (fun z t ↦ u.minimum s j (outside_analytic _ _ _ _) (split s j _) (m t))
    t (by rwa [mem_ball,dist_comm,h]) ?_
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right (u.estimate a l) e,k,
    mul_le_mul_of_nonneg_left v q]

public lemma cancel (u : Geometry c n R 4 B) (s : c ∉ attracting)
    (a : 1 ≤ C) (m : Low c C n) (j : i ≤ n) (l : Real.log (((n:ℝ)+1)^3*C) ≤ 4*B)
    (k : A*R = B*d) (v : d ≤ R) (h : dist c y = d) :
    ‖dyn c n‖ ≤ C * (Real.exp (264*A) * ‖Crowd.outside c n i (2*(4*R)) y‖) := by
  have e : 0 ≤ d := by rw [← h]; exact dist_nonneg
  have q := nonneg_of_mul_nonneg_left (k.ge.trans' (mul_nonneg (zero_le_one.trans u.large) e))
    u.positive
  by_cases b : ‖Crowd.outside c n i (2*(4*R)) y‖ ≤ C
  · have w := (dist_comm y c).trans h
    have t := shift u s a j l k v w.le w b
    rw [outside_base s] at t
    exact (m i j).trans (mul_le_mul_of_nonneg_left t (zero_le_one.trans a))
  have K : 1 ≤ Real.exp (264*A) := Real.one_le_exp (by positivity)
  exact m.bounded.trans (le_mul_of_one_le_right (zero_le_one.trans a)
    (one_le_mul_of_one_le_of_one_le K (a.trans (not_le.mp b).le)))

end Layer

end
end MandelbrotArea.Periods.Surgery
