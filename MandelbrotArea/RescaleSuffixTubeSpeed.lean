module

public import MandelbrotArea.RescaleSuffixTubeData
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
# Relative derivatives along paths that omit precritical points up to a variable cutoff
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

open PhaseTube RootRing

public theorem speed_bound (b : 1 ≤ K) (B : ℝ) (t : 1 ≤ T) (q : 0 < η) (r : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {k i : ℕ} {r₀ : ℝ}, Control c k r₀ K B →
      c ∉ attracting → i < k → c ∈ PhaseTube.region c k T η (r₀^2) → x ∈ PhaseTube.region c k T η (r₀^2) →
      Growth.Crossing (PhaseTube.region c k T η (r₀^2)) (η/8*r₀^2) c x →
      r₀^2*Rescaling.speed c i x ≤ C := by
  let ε := η/8
  have p : 0 < ε := by unfold ε; positivity
  obtain ⟨W,m,V⟩ := PhaseTube.ordering
  obtain ⟨N,G⟩ := capacity T p
  obtain ⟨M,u,H⟩ := PhaseTube.floor b t q r
  obtain ⟨C₁,a₁,F⟩ := SuffixTube.log_bound p B u G
  obtain ⟨C₂,_,J⟩ := PhaseTube.mark p m G
  refine ⟨max C₁ C₂,a₁.trans (le_max_left _ _),?_⟩
  intro c x k i r₀ a s l o U g
  obtain ⟨_,h⟩ := a.clean
  let d := r₀^2
  have y : 0 < d := h.pos
  have Z (z) (v : z ∈ PhaseTube.region c k T η d) (w) (j : w ∈ ball z (2*(ε*d))) :
      w ∈ PhaseTube.region c k (T+1) (η/2) d :=
    PhaseTube.enlarge r y v (by unfold ε at j; linarith only [mem_ball.mp j,mul_pos q y])
  by_cases P : Radial c k i W
  · apply le_trans _ (le_max_left _ _)
    apply F a.pos (fun _ e ↦ e.1) o g (iterate_entire c i)
    · intro z v w j
      exact H h s l (PhaseTube.enlarge r y v (by unfold ε at j;linarith only [mem_ball.mp j]))
    · intro z v w j
      rw [(state c w i).2.deriv]
      exact unramified fun _ a ↦ PhaseTube.free y (half_pos q) (Z _ v _ j) (a.trans l)
    rw [(state c c i).2.deriv,← critical_eq]
    exact a.minimum _ l (V s P)
  unfold Radial at P
  push Not at P
  obtain ⟨a,w,L,E,D,R⟩ := P
  have w₀ : w ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at R
    exact (norm_pos_iff.mpr (LocalSize.no_zero s i)).not_ge R
  apply le_trans _ (le_max_right _ _)
  apply J y (fun _ e ↦ e.1) U g (iterate_entire c i) _ w₀
  · rwa [← critical_eq]
  · rwa [← critical_eq]
  intro v V w' j
  have Y := Z _ V _ j
  refine ⟨PhaseTube.free y (half_pos q) Y l,?_⟩
  intro e
  apply PhaseTube.free y (half_pos q) Y (show a+i < k by omega)
  rw [iterate_add_apply,e,E]

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
