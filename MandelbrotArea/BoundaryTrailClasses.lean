module

public import MandelbrotArea.BoundaryTrailTransfer
public import MandelbrotArea.BoundaryTrailWitnessMove
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Comparison of all first path choices on a common return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

public lemma Weak.to_smaller (h : Weak b m n x ψ φ) (z : Exits m n J x ψ)
    (r : k+k+J+2 ≤ n) (p : 2 ≤ j) (q : j ≤ n) (lo : b.r < s) (hi : s < 1)
    (a : Inner m x (ψ '' disk) (φ '' disk) D) (sub : cut m x (ψ '' disk) k ⊆ D)
    (t : FirstOut m x D d) (l : n ≤ e) (v : FirstOut m x (ψ '' ball 0 s) e)
    (α : γ ∈ trails 0 ((mark m 1).eval x) (terminal m x D d))
    (β : η ∈ trails 0 ((mark m 1).eval x) (terminal m x (ψ '' ball 0 s) e)) :
    JoinedIn (ratioPaths ((mark m 1).eval x) ((mark m j).eval x)) γ η := by
  obtain ⟨i,w⟩ := first_out z Subset.rfl
  have bound : n ≤ i := w.depth (fun _ u => image_mono b.inner_disk (h.early _ u))
  obtain ⟨θ,o⟩ := w.path h.base.ne h.inner (by omega)
  exact (h.transfer z r p q a sub t w α o).trans
    (w.adjacent v h.base.ne h.inner (h.smaller lo hi) (h.smaller lo hi).sub
      (h.smaller_adjacent lo) z (by omega) (by omega) p q o β)

/-- The first family of frontier paths is independent of the weak
charts and of the target radii chosen to avoid boundary hits. -/
public theorem starts_agree (b : Sizes) (J : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {m n : ℕ} {x : ℂ}, N ≤ n → Stops b m n J x →
      ∀ j, 2 ≤ j → j ≤ n → ∀ γ ∈ starts b m n x, ∀ η ∈ starts b m n x,
        JoinedIn (ratioPaths ((mark m 1).eval x) ((mark m j).eval x)) γ η := by
  obtain ⟨k,_,o⟩ := common_depth b
  refine ⟨k+k+J+2,by omega,?_⟩
  rintro m n x r stop j p q γ ⟨ψ,φ,h,s,h₁,h₂,d,h₃,h₄,h₅⟩ η ⟨g,f,w,t,w₁,w₂,e,w₃,w₄,w₅⟩
  let D := connectedComponentIn ((ψ '' disk) ∩ (g '' disk)) 0
  have common (ψ φ g f : ℂ → ℂ) (h : Weak b m n x ψ φ) (w : Weak b m n x g f) :
      cut m x (ψ '' disk) k ⊆ connectedComponentIn ((ψ '' disk) ∩ (g '' disk)) 0 := by
    rw [← survive_cut]
    exact (survives_mono (Nat.le_succ k)).trans (o m n (by omega) x _ _ _ _ h w)
  have sub : cut m x (ψ '' disk) k ⊆ D := common _ _ _ _ h w
  have sub' : cut m x (g '' disk) k ⊆ D := by
    unfold D
    rw [inter_comm]
    exact common _ _ _ _ w h
  have value : (mark m 1).eval x ∈ D := sub (h.cut_marked (by omega))
  have A := h.cross w value
  have B : Inner m x (g '' disk) (f '' disk) D := by
    unfold D
    rw [inter_comm]
    exact w.cross h (by rw [inter_comm]; exact value)
  obtain ⟨i,u⟩ := first_out (stop _ _ h) A.sub
  have bound := h.first_depth sub u
  obtain ⟨θ,l⟩ := u.path h.base.ne A (by omega)
  exact (h.to_smaller (stop _ _ h) r p q h₁ h₂ A sub u h₃ h₄ l h₅).symm.trans
    (w.to_smaller (stop _ _ w) r p q w₁ w₂ B sub' u w₃ w₄ l w₅)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
