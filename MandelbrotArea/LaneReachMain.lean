module

public import MandelbrotArea.LaneReachUnion
public import MandelbrotArea.LaneReachStart
public import MandelbrotArea.LaneReachAdvance
public import MandelbrotArea.LaneReachMetric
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
# Uniform mark count after successive discoveries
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
  {D₀ : Idx → Set ℂ} {α : ℕ → ℝ} {u₀ : ℕ → ℕ} {h₀ d₀ : ℕ}

/-- Each incoming direction determines its source label. The cost
per source mark counts the possible distinct physical terminal marks. -/
public theorem Layout.enlarge_size [Fintype Idx]
    (f : ∀ (l : Lane S × Bool) a, (Lane.arrivals l Q a).Finite ∧ (Lane.arrivals l Q a).ncard ≤ d₀)
    (b : ∀ i, (S.incoming i θ).ncard ≤ q)
    (s : ∀ i, (D₀ i).Finite ∧ (D₀ i).ncard ≤ n) (i : Idx) :
    (S.enlarge Q θ D₀ i).Finite ∧ (S.enlarge Q θ D₀ i).ncard ≤ (1+d₀*q)*n := by
  let := Lane.finite S
  obtain ⟨p,u⟩ := finite_union_size (S.incoming i θ).toFinite (b i)
    (U := fun l => ⋃ a ∈ D₀ (Lane.source l), Lane.arrivals l Q a) (n := n*d₀)
    (fun l _ => finite_union_size (s _).1 (s _).2 (fun a _ => f l a))
  unfold Layout.enlarge
  exact ⟨(s i).1.union p,(ncard_union_le _ _).trans
    ((Nat.add_le_add (s i).2 u).trans_eq (by ring))⟩

/-- The bound only uses the number of discoveries and the thresholds,
regardless of the number of intervening revisits. -/
public theorem Layout.reached_size [Fintype Idx]
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x)
    (b : j ≤ N*(m+1)) (p : ∀ h < h₀, 0 < α h)
    (w : ∀ h < h₀, ∀ i, S.width i ≤ (u₀ h:ℝ) * α h) :
    ∀ i, (S.reached (P ∘ quad x)^[j] α h₀ i).Finite ∧
      (S.reached (P ∘ quad x)^[j] α h₀ i).ncard ≤ reachBound (2^N) u₀ h₀ := by
  induction h₀ with
  | zero => intro i; simp [Layout.reached,reachBound]
  | succ h ih =>
    rw [Layout.reached,reachBound]
    exact Layout.enlarge_size (fun l a => Lane.arrivals_count d c pos e l a b)
      (fun i => (S.selected_degree i (p h (Nat.lt_succ_self _))
        (w h (Nat.lt_succ_self _) i)).2)
      (ih (fun i a => p _ (Nat.lt_succ_of_lt a)) (fun i a => w _ (Nat.lt_succ_of_lt a)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
