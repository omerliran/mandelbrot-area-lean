module

public import MandelbrotArea.PathRejectShort
public import MandelbrotArea.PathRejectLong
public import MandelbrotArea.PathRejectAccept
public import MandelbrotArea.PathRejectOuter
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
# Total transverse loss for rejected or frequent traversals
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

/-- The loss is simultaneous across all leaf rectangles. The leaf stage
and the target of the departure tests can be different. -/
public theorem AtStage.path_loss (h : AtStage B x ψ φ s T k₀ u)
    (d : MarkedBlock δ b₀ m n x ψ φ s T k₀ P)
    (e : B.marks = labels m x) (z : u+j ≤ 8*(m+1)) (b : j ≤ N*(m+1))
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (p₀ : ∀ i < h₀, 0 < α i) (w₀ : ∀ i < h₀, ∀ l, B.width l ≤ (u₀ i:ℝ) * α i)
    (v : ∀ i, B.width i ≤ ω) (t₀ : 0 < n₀) (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (fun L => B.rejected x P j α h₀ L ∨
      B.frequent (P ∘ quad x)^[j] α h₀ n₀ L) ≤
      ((∑ i : Fin h₀, (reachBound (2^N) u₀ i:ℝ) * (2:ℝ)^N *
        (((m+1:ℕ):ℝ) * (4 * Real.exp π + (32/5)*α i)))) +
      ((reachBound (2^N) u₀ h₀:ℝ) * (2:ℝ)^N * (((m+1:ℕ):ℝ) * ω)) / (n₀:ℝ)^2 := by
  obtain ⟨_,p,t⟩ := h.rejected_test d e z b apart p₀ w₀
  obtain ⟨_,q,r⟩ := h.frequent_test d e z b apart p₀ w₀ v n₀
  refine (A.transverse_or _ _).trans (add_le_add ?_ ?_)
  · simpa only [Nat.cast_one,one_pow,mul_one] using A.test_transverse p t
  · exact (le_div_iff₀ (by positivity)).mpr (A.test_transverse q r)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
