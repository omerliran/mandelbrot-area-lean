module

public import MandelbrotArea.SurgeryDeepTube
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
# The derivative obstruction including all full parameter disks and all compatible centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


@[expose] public def tubeWalls (c : ℂ) (A : ℝ) :=
  ∀ B : ℝ, A ≤ B → ∀ L : ℝ, 1 ≤ L →
    ∀ᶠ q : ℕ in atTop, ∀ {U W}, Level c q U W →
      ∃ S η, Perturb.Fixed c q U S η ∧ ∀ s ∈ Ico (0:ℝ) 1, ∀ C : ℝ, 0 < C →
        ∀ ε : ℝ, 0 < ε → ∃ᶠ m : ℕ in atTop,
          ‖point c 0 (m*q)‖ < ε ∧ ‖dyn c (m*q)‖ < A ∧
          ∃ E, Passage c q S m (room c ε (m*q) B) L E ∧ deep c q U S m L s ε C B E ∧
            ∃ x ∈ E, ∃ z ∈ ball c ε, 0 < dist c x ∧
              dist c x = L * dist x z ∧ ‖dyn z (m*q)‖ = B

public theorem allWalls.tubes (h : allWalls c A) (u : InfiniteReturns c)
    (f : ¬Ample c) (a : 1 ≤ A) : tubeWalls c A := by
  intro B b L l
  filter_upwards [h B b L l] with q t U W k
  obtain ⟨S,η,g,r⟩ := t k
  refine ⟨S,η,g,fun s d C p ε e ↦ ?_⟩
  obtain ⟨δ,v,w⟩ := deep_tube g k u f (a.trans b) (one_pos.trans_le l) d.1 d.2 e p
  apply ((r _ (lt_min e v)).and_eventually (eventually_gt_atTop 0)).mono
  rintro m ⟨⟨y,j,t⟩,p₀⟩
  obtain ⟨E,h,_,x,z₀,z,y₀,t⟩ := t B ⟨b,le_rfl⟩ L ⟨l,le_rfl⟩
  have i : room c (min ε δ) (m*q) B ⊆ room c ε (m*q) B :=
    inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _))
  exact ⟨(lt_min_iff.mp y).1,j,E,⟨h.toTrace,h.parameters.trans i,
    fun x z ↦ (h.width x z).trans i⟩,w p₀ (min_le_right _ _) (lt_min_iff.mp y).2 h,
    x,z₀,z,ball_subset_ball (min_le_left _ _) y₀,t⟩

public theorem tubes :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c}, InfiniteReturns c → ¬Ample c →
      ThickAt (interior exceptional)ᶜ c → tubeWalls c A := by
  obtain ⟨A,p,h⟩ := walls
  exact ⟨A,p,fun u f v ↦ (h u f v).tubes u f p⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
