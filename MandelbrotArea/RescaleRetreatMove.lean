module

public import MandelbrotArea.RescaleCrowdWindow
public import MandelbrotArea.RescalePassageDerivative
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
# Value control along a connected chain of univalent disks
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

public theorem movement (T : ℝ) (v : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {S : Set ℂ} {d : ℝ} {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f univ → 0 < d → IsPreconnected S → c ∈ S → x ∈ S →
      (∀ z ∈ S, dist z c ≤ T*d) →
      (∀ z ∈ S, z ≠ c → InjOn f (ball z (d/M))) →
      dist (f x) (f c) ≤ C*d*‖deriv f c‖ := by
  let ε := 1/(16*M)
  have p : 0 < ε := by unfold ε;positivity
  obtain ⟨m,g⟩ := capacity T p
  obtain ⟨A,a,F⟩ := Passage.end_slope T v p
  let J := 2*ε*A
  have o : 0 < J := by unfold J;positivity
  refine ⟨((2*m+1:ℕ):ℝ)*J,by positivity,?_⟩
  intro c x S d f U r k b y t h
  have L (z) (w : z ∈ S) : ‖deriv f z‖ ≤ A*‖deriv f c‖ :=
    F U r t (fun _ j e _ ↦ h _ j e) (fun _ l ↦ PhaseHull.cross k b w (mul_pos l r))
  let P := fun i : ℕ ↦ fun z ↦ dist (f z) (f c) ≤ (i:ℝ)*J*d*‖deriv f c‖
  apply Growth.propagate (P:=P) g r t (PhaseHull.cross k b y (mul_pos p r))
  · simp [P]
  · intro i z u
    unfold P at *
    push_cast
    linarith only [u,show 0 ≤ J*d*‖deriv f c‖ by positivity]
  intro i z _ w l D H
  unfold P at *
  push_cast
  by_cases q : w = c
  · rw [q,dist_self];positivity
  have j : 8*dist z w < d/M := by
    have e : ε*d = d/M/16 := by unfold ε;ring
    linarith only [D,e,show 0 < d/M by positivity]
  have Z := (physical_growth (U.mono (subset_univ _)) (h _ l q) j).1
  have E := mul_le_mul (mul_le_mul_of_nonneg_left D (by norm_num : (0:ℝ) ≤ 2))
    (L _ l) (norm_nonneg _) (by positivity)
  have V : dist (f z) (f w) ≤ J*d*‖deriv f c‖ :=
    (Z.trans E).trans_eq (by unfold J;ring)
  linarith only [H,V,dist_triangle (f w) (f z) (f c),dist_comm (f z) (f w)]

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
