module

public import MandelbrotArea.PathScaleFrequent
public import MandelbrotArea.PathScaleRejected
public import MandelbrotArea.PathScaleSchedule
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
# One hundredth loss plus a uniform additive constant per label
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
  {U : Set ℂ} {p : ℂ → C(I,ℂ) → Prop} {w w' : List C(I,ℂ)}
  {n₀ : ℕ}
  {d h i₀ : ℕ} {y : ℝ}

/-- Both losses together use at most one hundredth of the scale plus
a constant per label that depends on N and the chosen stopping count. -/
public theorem AtStage.scale_loss (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (a : 0 < h₀) (p : 0 < ω) (v : ∀ i, B.width i ≤ ω)
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (fun L => B.rejected x P j (widthCut (2^N) h₀ ω) h₀ L ∨
      B.frequent (P ∘ quad x)^[j] (widthCut (2^N) h₀ ω) h₀ (visitLimit (2^N) h₀) L) ≤
      ((m+1:ℕ):ℝ) * (cutoffCost (2^N) h₀ + ω/100) := by
  have g : 0 < (2:ℕ)^N := by positivity
  have k : 0 ≤ ((m+1:ℕ):ℝ) := Nat.cast_nonneg _
  have t := h.path_loss (h₀ := h₀) (u₀ := choiceQuota (2^N) h₀)
    (α := widthCut (2^N) h₀ ω) d e z b apart (fun i _ => cutoff_pos g a p i)
    (fun i _ l => (v l).trans_eq (quota_width g a ω i).symm) v (limit_pos g h₀) A
  simp only [reach_pool] at t
  have l := cutoff_sum g a k p
  have u := visit_loss g h₀ k p
  simp only [Nat.cast_pow,Nat.cast_ofNat] at l u
  refine t.trans ((add_le_add l u).trans_eq ?_)
  ring

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
