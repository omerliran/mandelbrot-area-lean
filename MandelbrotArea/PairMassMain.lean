module

public import MandelbrotArea.PairMassUnion
public import MandelbrotArea.PairMassSingle
public import MandelbrotArea.PairMassCheap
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
# The transverse bound for complete codes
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
  {x₁ x₂ : ℂ} {p₀ : markSet m x P j ⊆ markSet m x P h}
  {Z : Finset (List C(I,ℂ))} {V₁ : Finset ℂ} {F' : Set (ℝ → ℂ)}
  {Idx : Type} {T₁ : Layout Idx}
  {P₁ P₂ : (ℝ → ℂ) → Prop} {U₁ : Finset ℂ}
  {Z₁ : ℂ → Finset (List C(I,ℂ))} {R₁ : Finset (ℂ × ℂ)}

/-- Charge inexpensive codes once per initial mark. For the rest,
charge sixteen tests once per ordered pair of distinct labels. -/
public theorem coveredByCodes.bound
    (size : ∀ a ∈ U₁, (Z₁ a).card ≤ c₀)
    (starts : ∀ i ∈ R₁, i.1 ∈ U₁)
    (ends : ∀ i ∈ R₁, i.1 ∈ labels m x ∧ i.2 ∈ labels m x)
    (keep : ∀ L ∈ F', ∀ i ∈ R₁, ∀ ω ∈ Z₁ i.1,
      ¬ CheapCode d i.1 ω → CodeLeaf d i.1 i.2 ω L → L ∈ F ∧ i.1 ≠ i.2)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : 4*(m+1) ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-4*(m+1))) (e : S.marks = labels m x)
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) (width : ∀ i, S.width i ≤ θ)
    (fam : CrossingFamily m x P K a₀ X) (sub : projectedGaps d F (4*(m+1)) ⊆ X)
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (coveredByCodes d F' R₁ Z₁) ≤
      U₁.card * (8*c₀) + R₁.card * ((θ + 4*c₀)/16) := by
  let initial (a : ℂ) (L : ℝ → ℂ) :=
    ∃ ω ∈ Z₁ a, CheapCode d a ω ∧ ∃ b, CodeLeaf d a b ω L
  let J (i : ℂ × ℂ) (L : ℝ → ℂ) :=
    i.1 ≠ i.2 ∧ L ∈ costlyLeaves d F i.1 i.2 (Z₁ i.1)
  have split : ∀ L, coveredByCodes d F' R₁ Z₁ L →
      (∃ a ∈ U₁, initial a L) ∨ ∃ i ∈ R₁, J i L := by
    intro L h
    rcases h.split starts with left | ⟨i,p,u',ω,g,t,c⟩
    · exact .inl left
    obtain ⟨r,ne⟩ := keep _ u' i p _ g t c
    exact .inr ⟨i,p,ne,r,ω,g,t,c⟩
  refine (A.transverse_mono split).trans ((A.transverse_or _ _).trans
    (add_le_add (A.transverse_union U₁ initial _ ?_) (A.transverse_union R₁ J _ ?_)))
  · exact fun a h => cheapCodes_bound d a (Z₁ a) (size a h) A
  intro i p
  by_cases r : i.1 = i.2
  · have t := (S.width_pos 0).trans_le (width 0)
    exact (A.transverse_mono (P₁ := J i) (P₂ := fun _ => False)
      (fun _ h => h.1 r)).trans (A.transverse_false.trans_le (by positivity))
  exact (A.transverse_mono (P₁ := J i) (P₂ := fun L => L ∈ costlyLeaves d F i.1 i.2 (Z₁ i.1))
    (fun _ h => h.2)).trans (costlyLeaves.bound (size _ (starts i p)) z u depth w y e
      apart thin small width (ends i p).1 (ends i p).2 fam sub r A)

/-- With at most p initial labels and 16p/5 ordered pairs, the
complete-code contribution uses one fifth of the leading width. -/
public theorem coveredByCodes.budget
    (size : ∀ a ∈ U₁, (Z₁ a).card ≤ c₀)
    (starts : ∀ i ∈ R₁, i.1 ∈ U₁)
    (ends : ∀ i ∈ R₁, i.1 ∈ labels m x ∧ i.2 ∈ labels m x)
    (keep : ∀ L ∈ F', ∀ i ∈ R₁, ∀ ω ∈ Z₁ i.1,
      ¬ CheapCode d i.1 ω → CodeLeaf d i.1 i.2 ω L → L ∈ F ∧ i.1 ≠ i.2)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : 4*(m+1) ≤ h) (depth : h ≤ 8*(m+1))
    (w : Layered m x P ψ φ s G k h D)
    (y : AtStage S x ψ φ s G k (h-4*(m+1))) (e : S.marks = labels m x)
    (apart : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (thin : ThinEnds B S α₀ ε) (small : ε ≤ 1/100) (width : ∀ i, S.width i ≤ θ)
    (fam : CrossingFamily m x P K a₀ X) (sub : projectedGaps d F (4*(m+1)) ⊆ X)
    (us : U₁.card ≤ m+1) (rs : (R₁.card : ℝ) ≤ 16/5*(m+1 : ℕ))
    (A : Layout Idx) [Fintype (Lane A)] :
    A.transverse (coveredByCodes d F' R₁ Z₁) ≤
      (m+1 : ℕ) * (θ/5 + 44/5*c₀) := by
  have t := (S.width_pos 0).trans_le (width 0)
  refine (coveredByCodes.bound size starts ends keep z u depth w y e apart thin small
    width fam sub A).trans ?_
  have q : (U₁.card : ℝ) ≤ (m+1 : ℕ) := Nat.cast_le.mpr us
  exact (add_le_add (mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ 8*c₀ by positivity))
    (mul_le_mul_of_nonneg_right rs (show (0:ℝ) ≤ (θ+4*c₀)/16 by positivity))).trans_eq
      (by ring)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
