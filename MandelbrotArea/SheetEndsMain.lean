module

public import MandelbrotArea.SheetEndsBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Recovering marked classes from the target and the inverse endpoints
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}

public theorem FullClass.toMark (h : FullClass Q G X Y r τ) (d : PhysicalSheet S Q G) :
    FromMark Q G Y r (τ 1) := by
  simpa only [backPath_zero] using h.reverse.fromMark d

/-- Given the actual inverse endpoints, distinct projected marks make
the ordered target pair sufficient. This also holds whenever the
two sets of critical visits are disjoint. -/
public theorem FullClass.ends_match
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (k : FullClass (P ∘ quad x)^[j] R X' Y' s ξ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (u : s < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (w : Disjoint (criticalTimes x P j (τ 0)) (criticalTimes x P j (τ 1)))
    (l : ξ 0 = τ 0) (t : ξ 1 = τ 1) (v : SameEnds X Y X' Y') :
    SheetMatch G R X Y X' Y' := by
  obtain ⟨g,D,L,T⟩ := v
  have h' := h.mono (le_max_left r s)
  have k' := k.mono (le_max_right r s)
  have l' := k'.fromMark b
  have t' := k'.toMark b
  rw [l] at l'
  rw [t] at t'
  exact ⟨g,D,L,T,FromMark.separated d (lt_max_of_lt_left p) (max_lt q u) c pos e w
    ((h'.fromMark a).predeck D L) l' ((h'.toMark a).predeck D T) t'⟩

/-- The criterion involves only equality of the two inverse endpoints
and simultaneous alignment of the ordered pair in the target. -/
public theorem FullClass.ends_iff [Fintype Idx]
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (k : FullClass (P ∘ quad x)^[j] R X' Y' s ξ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (u : s < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (w : (P ∘ quad x)^[j] (τ 0) ≠ (P ∘ quad x)^[j] (τ 1)) :
    Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ ↔
      ξ 0 = τ 0 ∧ ξ 1 = τ 1 ∧ SameEnds X Y X' Y' := by
  have iff := h.same_iff k a b d p q u c pos e
  exact ⟨fun z => ⟨z.zero,z.one,(iff.mp z).ends⟩,
    fun ⟨l,t,v⟩ => iff.mpr (h.ends_match k a b d p q u c pos e (criticalTimes_disjoint w) l t v)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
