module

public import MandelbrotArea.FollowTipBasic

/-!
# A common tip determines the cap class in the full inverse image
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {r : ℝ}
  {m : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ} {R : ℂ → ℂ} {U : Set ℂ}

public theorem CapChart.preimage (d : CapChart (labels m x) U z R)
    (c : Cycles m x P) (p : 0 < m) (j : ℕ) :
    OnlyTips ((P ∘ quad x)^[j] ⁻¹' labels m x) ((P ∘ quad x)^[j] ⁻¹' U) := by
  intro a b γ η l n h k e
  have u : (P ∘ quad x)^[j] a ∈ U := h.start ▸ h.inside 0
  have v : (P ∘ quad x)^[j] b ∈ U := k.start ▸ k.inside 0
  exact full_tip_same c p d h k ((d.unique _ u).mp l) ((d.unique _ v).mp n) e

public theorem Layout.only_tips (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (p : 0 < m) (e : S.marks = labels m x) (i : Idx)
    (l : 0 < r) (q : r < 1/2) (j : ℕ) :
    OnlyTips ((P ∘ quad x)^[j] ⁻¹' S.marks) ((P ∘ quad x)^[j] ⁻¹' S.pool i r) := by
  obtain ⟨f,h,a⟩ := S.pool_chart i l q
  have u : CapChart S.marks (S.pool i r) (S.chart i 0) f :=
    ⟨h,a,fun _ n => S.pool_mark d q.le n⟩
  rw [e] at u ⊢
  intro _ _ _ _ v w t s b
  exact u.preimage c p j v w t s b

end MandelbrotArea.Periods.Renorm.Coverage.Surface
