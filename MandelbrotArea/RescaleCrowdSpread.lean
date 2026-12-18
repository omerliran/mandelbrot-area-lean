module

public import MandelbrotArea.RescaleCrowdCover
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
# Selecting well separated roots along a single chain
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public lemma through (l : r ≤ R) (h : Joins U (closedBall a r) ε x)
    (p : R < dist x a) : ∃ y ∈ U, R < dist y a ∧ dist y a ≤ R+ε := by
  induction h with
  | start j => exact False.elim (p.not_ge ((mem_closedBall.mp j).trans l))
  | @next x y _ j b ih =>
    rcases le_or_gt (dist x a) R with v|v
    · exact ⟨y,j,p,by linarith only [dist_triangle y x a,dist_comm x y,b,v]⟩
    exact ih v

public lemma spread (p : 0 < s) (b : ((m:ℝ)+1)*s ≤ H) (u : 4*ε ≤ s)
    (w : Crosses U a (d-H) (d+H) ε) :
    ∃ F : Fin m → ℂ, (∀ i, F i ∈ U ∩ closedBall a (d+H)) ∧
      ∀ i j, i ≠ j → s/2 < dist (F i) (F j) := by
  have t : 0 < H := lt_of_lt_of_le (by positivity) b
  obtain ⟨x,_,h,k⟩ := w
  have G (i : Fin m) : ∃ y ∈ U ∩ closedBall a (d+H),
      d+(i.val:ℝ)*s < dist y a ∧ dist y a ≤ d+(i.val:ℝ)*s+ε := by
    have l : (i.val:ℝ) ≤ (m:ℝ) := by exact_mod_cast i.isLt.le
    apply through (by linarith only [t,show 0 ≤ (i.val:ℝ)*s by positivity]) h
    linarith only [b,k,u,p,mul_le_mul_of_nonneg_right l p.le]
  choose F f g using G
  have Y (i j : Fin m) (v : i < j) : s/2 < dist (F i) (F j) := by
    have l : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from v)
    linarith only [(g i).2,(g j).1,u,p,mul_le_mul_of_nonneg_right l p.le,
      dist_triangle (F j) (F i) a,dist_comm (F i) (F j)]
  refine ⟨F,f,fun i j e ↦ ?_⟩
  rcases lt_or_gt_of_ne e with l|l
  · exact Y i j l
  rw [dist_comm]
  exact Y j i l

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
