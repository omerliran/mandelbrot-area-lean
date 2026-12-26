module

public import MandelbrotArea.ExitChargeWidth
public import MandelbrotArea.ExitChargeLabels
public import MandelbrotArea.ExitChargeCount
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# One width budget per crossing center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}
  {S : Layout (Fin (m+1))} {u₀ : ℕ} {α₀ : Fin (m+1) → ℝ}
  {J₀ : Set ℝ} {θ : ℝ}
  {ι : Type} {V₀ W₀ : ℂ → ℝ} {c₀ : ℕ} {U₀ : Set ℂ}
  {T₀ : ℂ → ℂ} {a₁ : ℂ} {l₀ : Lane S × Bool}

/-- At a fixed crossing center, pay for one path per selected exit.
All other physical paths with those endpoints use the same test. -/
public theorem ExitPath.charge {Y₀ : Finset ℂ}
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (start : (P ∘ quad x)^[j] a ∈ S.marks)
    (size : Y₀.card ≤ c₀) (width : ∀ i, S.width i ≤ θ)
    (inj : InjOn (P ∘ quad x)^[j] (↑Y₀ : Set ℂ))
    (diff : ∀ y ∈ Y₀, (P ∘ quad x)^[j] a ≠ (P ∘ quad x)^[j] y)
    (dist : DistinctEndsUp m x P X j)
    (vis : ∀ y ∈ Y₀, ∃ γ, ExitPath S x P j X a y γ) :
    ∃ V, StripCost V (θ + 4*c₀) ∧
      ∀ y ∈ Y₀, ∀ η, ExitPath S x P j X a y η → RunTest S x P j η V := by
  obtain ⟨i,t⟩ := start
  choose paths w using fun y : ↥Y₀ => vis y.val y.property
  choose tags carry cost using fun y => (w y).lane
  have ends (y) := Lane.projected_labels (carry y) (w y).left (w y).right
  have unique : Injective tags := by
    intro y z k
    apply Subtype.ext
    exact inj y.property z.property
      ((ends y).2.symm.trans ((congrArg (fun l => S.chart (Lane.target l) 0) k).trans
        (ends z).2))
  have source (y) : Lane.source (tags y) = i :=
    Layout.label_center apart ((ends y).1.trans t.symm)
  have bound := Layout.one_source tags i unique source
  rw [Fintype.card_coe] at bound
  obtain ⟨V,c,h⟩ := StripCost.sum_runs cost
  refine ⟨V,c.mono (bound.trans (add_le_add (width i)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size) (by norm_num)))),?_⟩
  intro y u η q
  exact (h ⟨y,u⟩).same ((w ⟨y,u⟩).same q dist (diff y u))

/-- Different codes may choose the same exit. Their number bounds
the size of the selected set even when one code has several walks. -/
public theorem ExitPath.charge_family [Fintype ι]
    {target : ι → ℂ} {paths : ι → C(I,ℂ)}
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (start : (P ∘ quad x)^[j] a ∈ S.marks)
    (size : Fintype.card ι ≤ c₀) (width : ∀ i, S.width i ≤ θ)
    (inj : InjOn (P ∘ quad x)^[j] U₀)
    (diff : ∀ y ∈ U₀, (P ∘ quad x)^[j] a ≠ (P ∘ quad x)^[j] y)
    (dist : DistinctEndsUp m x P X j)
    (mem : ∀ i, target i ∈ U₀)
    (vis : ∀ i, ExitPath S x P j X a (target i) (paths i)) :
    ∃ V, StripCost V (θ + 4*c₀) ∧ ∀ i, RunTest S x P j (paths i) V := by
  let R := Finset.univ.image target
  have sub : (↑R : Set ℂ) ⊆ U₀ := by
    intro y t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact mem i
  have seen : ∀ y ∈ R, ∃ γ, ExitPath S x P j X a y γ := by
    intro y t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp t
    exact ⟨_,vis i⟩
  have card : R.card ≤ c₀ := Finset.card_image_le.trans (Finset.card_univ.trans_le size)
  obtain ⟨V,t,q⟩ := ExitPath.charge apart start card width (inj.mono sub)
    (fun y u => diff y (sub u)) dist seen
  exact ⟨V,t,fun i => q _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ (vis i)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
