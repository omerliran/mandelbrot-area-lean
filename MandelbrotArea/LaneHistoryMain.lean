module

public import MandelbrotArea.LaneHistoryStable
public import MandelbrotArea.LaneHistoryEarlier
public import MandelbrotArea.LaneHistoryReverse
public import MandelbrotArea.LaneHistoryUnique
public import MandelbrotArea.LaneHistoryDistinct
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
# A closed family from one level without a new lane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n h j i k : ℕ} {x a b c : ℂ} {P : ℂ ≃ₜ ℂ} {γ η ξ : C(I,ℂ)}
  {X Y : Set C(I,ℂ)} {M K : Set ℂ} {A : ℕ → Set C(I,ℂ)}
  {Idx : Type} {S : Layout Idx} {H : Set (Lane S)}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {s r : ℝ} {G : ℕ → ℂ → ℂ}
  {b₀ : Sizes} {a₀ : ℝ}

public theorem Layout.mem_usedThrough (d : γ ∈ A j)
    (e : ∃ l : Lane S × Bool, Lane.carries l γ) (q : j ≤ n) :
    γ ∈ S.carried (S.usedThrough A n) := by
  obtain ⟨l,w⟩ := e
  exact ⟨l,⟨j,q,γ,d,l.2,w⟩,w⟩

public theorem LiftJoin.congr (h : LiftJoin m x P X η)
    (q : Same (labels m x) γ η) : LiftJoin m x P X γ := by
  obtain ⟨ξ,w,u⟩ := h
  exact ⟨ξ,q.trans w,u⟩

/-- A single level with no new lane supplies all one-step realizations.
Later levels may still introduce new lanes. -/
public theorem Layout.realized_at
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (e : S.marks = labels m x)
    (endpoints : ∀ j ≤ n+1, ∀ γ ∈ A j, ∃ l : Lane S × Bool, Lane.carries l γ)
    (step : ∀ j ≤ n, ∀ γ ∈ A j, LiftJoin m x P (A (j+1)) γ)
    (eq : S.usedThrough A (n+1) = S.usedThrough A n) :
    Realized m x P (S.carried (S.usedThrough A n)) := by
  intro γ g
  have p := Layout.carried_horizontal g
  rw [e] at p
  refine ⟨p,?_⟩
  obtain ⟨j,h,η,r,w⟩ := Layout.earlier g d
  have v := Nat.succ_le_succ h
  have sub : A (j+1) ⊆ S.carried (S.usedThrough A n) := by
    rw [← eq]
    exact fun ξ u => Layout.mem_usedThrough u (endpoints _ v ξ u) v
  have t := (step _ h _ r).mono sub
  rw [e] at w
  rcases w with w | w
  · exact t.congr w
  exact (t.reverse (fun _ y => Layout.carried_reverse y)).congr w

/-- Find an unoriented lane family closed under one-step realization
which contains every projected occurrence through depth four periods. -/
public theorem Layout.realized_history
    (d : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (e : B.marks = labels m x)
    (endpoints : ∀ j ≤ 8*(m+1), ∀ γ ∈ A j, ∃ l : Lane B × Bool, Lane.carries l γ)
    (step : ∀ j < 8*(m+1), ∀ γ ∈ A j, LiftJoin m x P (A (j+1)) γ) :
    ∃ H : Set (Lane B), Realized m x P (B.carried H) ∧
      ∀ j ≤ 4*(m+1), A j ⊆ B.carried H := by
  obtain ⟨n,l,r,w⟩ := B.stable_level A
  refine ⟨_,Layout.realized_at d e (fun j h => endpoints j (h.trans r))
    (fun j h => step j (h.trans_lt r)) w,?_⟩
  intro j h γ u
  exact Layout.mem_usedThrough u (endpoints j ((h.trans l).trans r.le) γ u) (h.trans l)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
