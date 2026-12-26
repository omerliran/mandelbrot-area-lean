module

public import MandelbrotArea.LaneRecordArrivals
public import MandelbrotArea.LaneRecordMove
public import MandelbrotArea.LaneRecordReps
public import MandelbrotArea.LaneRecordCost
public import MandelbrotArea.LaneRecordMatch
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
# Finite physical representatives and terminal marks at fixed direction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}
  {Y : Side S} {E' : Passage S} {τ ξ η : C(I,ℂ)} {m j u k₀ N : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {B : Layout (Fin (m+1))}
  {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {δ : ℝ}
  {l k' : Lane S × Bool} {θ ω : ℝ} {q : ℕ}
  {f g : ↥disk → ℂ} {b₁ : ℂ}

/-- At most two choices per period, even before forgetting any marks.
Representatives are taken from the recorded paths themselves. -/
public theorem Lane.representatives [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x) (l : Lane S × Bool) (a₀ : ℂ)
    (b : j ≤ N*(m+1)) :
    ∃ Z : Finset C(I,ℂ), Z.card ≤ 2 ^ N ∧
      (∀ ξ ∈ Z, ξ ∈ Lane.records l (P ∘ quad x)^[j] a₀) ∧
      ∀ τ ∈ Lane.records l (P ∘ quad x)^[j] a₀, ∃ ξ ∈ Z,
        Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ := by
  obtain ⟨h,t⟩ := sheetSet_count d (r := 1/4) (by norm_num) (by norm_num) c pos e
    (S.side (Lane.source l)) a₀ j
  let p (τ : C(I,ℂ)) (f : ↥disk → ℂ) := τ 0 = a₀ ∧ Lane.record l (P ∘ quad x)^[j] τ f
  obtain ⟨Z,m₀,v,w⟩ := finite_representatives (p := p)
    (r := Same ((P ∘ quad x)^[j] ⁻¹' S.marks)) h
    (t.trans (Nat.pow_le_pow_right (by norm_num) (criticalTimes_bound c a₀ b)))
    (fun _ _ _ _ a b => a.2.same b.2 d c pos e)
  refine ⟨Z,m₀,fun ξ i => ?_,fun τ i => ?_⟩
  · obtain ⟨f,_,a,g⟩ := v ξ i
    exact ⟨a,f,g⟩
  obtain ⟨rfl,f,g⟩ := i
  exact w τ f g.sheet ⟨rfl,g⟩

public theorem Lane.arrivals_count [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x) (l : Lane S × Bool) (a₀ : ℂ)
    (b : j ≤ N*(m+1)) :
    (Lane.arrivals l (P ∘ quad x)^[j] a₀).Finite ∧
      (Lane.arrivals l (P ∘ quad x)^[j] a₀).ncard ≤ 2 ^ N := by
  obtain ⟨_,z,_,p⟩ := Lane.representatives d c pos e l a₀ b
  exact Lane.arrivals_bound z p

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
