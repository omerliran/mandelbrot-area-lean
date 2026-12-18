module

public import MandelbrotArea.PreimagePair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Uniformly control the displacement relative to every earlier preimage without a count of equal-period centers.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Nearest
variable (found : Nearest a n r) (s : Anchor a R n g)
    (high : gapCost 4096 < R*‖centerDerivative a n‖)
include found s high

public lemma witness (b : x ∈ ball a (band R)) :
    ∃ j < n, ∃ Z, Pull a R j Z ∧ dist (Z a) a ≤ 10^10*r ∧
      dist x (g x) ≤ 10^54 * dist (Z x) (g x) := by
  by_cases k : Packed a n r
  · obtain ⟨y,⟨j,w,d⟩,f⟩ := found.attains
    obtain ⟨Y,m,e⟩ := moving s.free w.le d s.pos
    have z (i) (u : i < n) : 100*dist (Y a) a ≤ ‖critical i a‖^2 := by
      by_contra! t
      rw [e,f] at t
      obtain ⟨l,o⟩ := found.choose k u (by linarith only [t,found.positive])
      have h := found.first.all_gaps found.short s.pos s.free o.index
      exact high.not_ge (h.trans (gapCost_mono (by positivity) o.bound))
    refine ⟨j,w,Y,m,by rw [e,f]; linarith only [found.positive],?_⟩
    have u := narrow s w m z b
    rw [dist_eq_norm,dist_eq_norm]
    linarith only [u,norm_nonneg (x-g x)]
  unfold Packed at k
  push Not at k
  obtain ⟨y,⟨i,w,z⟩,m,t,⟨j,e,h⟩,l,d⟩ := k
  obtain ⟨Y,u,rfl⟩ := moving s.free w.le z s.pos
  obtain ⟨Z,q,rfl⟩ := moving s.free e.le h s.pos
  exact ⟨i,w,Y,u,m,pair s w e u q found.positive (found.minimum _ ⟨i,w,z⟩) m l d
    (ball_subset_ball (band_le s.pos) b)⟩

public theorem bounded (w : i < n) (u : Pull a R i Y) (b : x ∈ ball a (band R)) :
    dist x (g x) ≤ 10^75 * dist (Y x) (g x) := by
  obtain ⟨j,l,Z,t,k,d⟩ := found.witness s high b
  have m := found.minimum _ ⟨i,w,u.ends _ (mem_ball_self s.pos)⟩
  have o := spread s l w t u (k.trans (mul_le_mul_of_nonneg_left m (by positivity)))
    (ball_subset_ball (band_le s.pos) b)
  linarith only [d,o,dist_nonneg (x:=Y x) (y:=g x)]

public lemma displacement (w : i < n) (u : Pull a R i Y) :
    AnalyticOnNhd ℂ (Graphs.relative id g Y) (ball a (band R)) ∧
    Graphs.relative id g Y a = 0 ∧ ∀ x ∈ ball a (band R),
      ‖Graphs.relative id g Y x‖ ≤ 10^75 := by
  have m := (ball_subset_ball (x:=a) (band_le s.pos)).trans (safe_sub s.pos)
  have y (z) (e : z ∈ ball a (band R)) := sub_ne_zero.mpr (distinct s w u (m e))
  refine ⟨fun z e ↦ (analyticAt_id.sub (s.pull.ana _ (m e))).div
    ((u.ana _ (m e)).sub (s.pull.ana _ (m e))) (y _ e),by simp [Graphs.relative,s.base],?_⟩
  intro x b
  rw [Graphs.relative,id_eq,norm_div,div_le_iff₀ (norm_pos_iff.mpr (y x b)),← dist_eq_norm,
    ← dist_eq_norm]
  exact found.bounded s high w u b

end Nearest

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
