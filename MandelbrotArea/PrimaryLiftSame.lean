module

public import MandelbrotArea.PrimaryLiftMarked

/-!
# Marked path homotopies and continuous squares

The two endpoints stay fixed along the homotopy. Only the interior of
the path parameter interval is required to avoid the marked set.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}

public lemma Same.left (h : Same M γ η) : γ ∈ freePaths M (γ 0) (γ 1) :=
  JoinedIn.source_mem h

public lemma Same.right (h : Same M γ η) : η ∈ freePaths M (γ 0) (γ 1) :=
  JoinedIn.target_mem h

public lemma Same.zero (h : Same M γ η) : η 0 = γ 0 := h.right.1

public lemma Same.one (h : Same M γ η) : η 1 = γ 1 := h.right.2.1

public lemma Same.symm (h : Same M γ η) : Same M η γ := by
  rw [Same,h.zero,h.one]
  exact JoinedIn.symm h

public lemma Same.trans (h : Same M γ η) (g : Same M η ξ) : Same M γ ξ := by
  rw [Same,h.zero,h.one] at g
  exact JoinedIn.trans h g

public lemma Same.horizontal (h : Same M γ η) (v : Horizontal M γ) : Horizontal M η := by
  rw [Horizontal,h.zero,h.one]
  exact ⟨v.1,v.2.1,h.right⟩

/-- Read a continuous square with fixed side values as a path of paths. -/
public theorem same_square (F : I × I → ℂ) (t : Continuous F)
    (s : ∀ u, F (0,u) = γ u) (e : ∀ u, F (1,u) = η u)
    (i : ∀ u, F (u,0) = γ 0) (j : ∀ u, F (u,1) = γ 1)
    (m : ∀ z : I × I, z.2 ≠ 0 → z.2 ≠ 1 → F z ∉ M) : Same M γ η := by
  let A : C(I × I,ℂ) := ⟨F,t⟩
  have a : A.curry 0 = γ := ContinuousMap.ext s
  have b : A.curry 1 = η := ContinuousMap.ext e
  exact ⟨⟨A.curry,a,b⟩,fun u ↦ ⟨i u,j u,fun v ↦ m (u,v)⟩⟩

/-- Evaluate the homotopy as a jointly continuous square. -/
public theorem Same.square (h : Same M γ η) :
    ∃ F : I × I → ℂ, Continuous F ∧ (∀ u, F (0,u) = γ u) ∧ (∀ u, F (1,u) = η u) ∧
      (∀ u, F (u,0) = γ 0) ∧ (∀ u, F (u,1) = γ 1) ∧
      ∀ z : I × I, z.2 ≠ 0 → z.2 ≠ 1 → F z ∉ M := by
  obtain ⟨p,k⟩ := h
  refine ⟨fun z ↦ p z.1 z.2,
    continuous_eval.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_,?_,fun u ↦ (k u).1,fun u ↦ (k u).2.1,fun z ↦ (k z.1).2.2 z.2⟩
  · exact fun u ↦ DFunLike.congr_fun p.source u
  exact fun u ↦ DFunLike.congr_fun p.target u

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
