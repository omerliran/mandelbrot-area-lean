module

public import MandelbrotArea.FiniteExteriorStep
public import MandelbrotArea.DiskSystemNest

/-!
# The support stays inside earlier disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}

public theorem MarkedBlock.decreasing (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : u₀ ≤ t₀) : holes m x ψ φ s G k t₀ ⊆ holes m x ψ φ s G k u₀ := by
  apply iUnion₂_mono
  intro i _
  exact h.block.frame.piece_anti h.block.slice G i (Nat.add_le_add_left (turns_mono m i p) k)

public theorem MarkedBlock.one_step (h : MarkedBlock r b m n x ψ φ s G k P) (u : ℕ) :
    MapsTo (quad x) (holes m x ψ φ s G k (u+1)) (holes m x ψ φ s G k u) := by
  intro z w
  obtain ⟨i,p,g⟩ := mem_iUnion₂.mp w
  refine mem_iUnion₂.mpr ⟨(i+1)%(m+1),Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m)),?_⟩
  rw [← h.forward_hole p u]
  exact mem_image_of_mem _ g

public theorem MarkedBlock.steps (h : MarkedBlock r b m n x ψ φ s G k P) (u t : ℕ) :
    MapsTo ((quad x)^[t]) (holes m x ψ φ s G k (u+t)) (holes m x ψ φ s G k u) := by
  induction t with
  | zero => exact mapsTo_id _
  | succ t ih =>
    rw [iterate_succ]
    exact ih.comp (h.one_step _)

/-- The orbit of the support through any admissible number of raw
steps stays strictly inside the corresponding earlier obstacles. -/
public theorem MarkedBlock.trapped (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : u₀+t₀ ≤ 8*(m+1)) :
    MapsTo ((quad x)^[t₀]) (interior (piece m x ψ φ s G 0 (k+8)))
      (interior (holes m x ψ φ s G k u₀)) := by
  have v : piece m x ψ φ s G 0 (k+8) ⊆ holes m x ψ φ s G k (8*(m+1)) := by
    intro w hw
    refine mem_iUnion₂.mpr ⟨0,Nat.zero_le m,?_⟩
    rwa [hole,turns_full (Nat.zero_le m)]
  have j := (h.steps u₀ t₀).mono_left (v.trans (h.decreasing p))
  intro y a
  exact interior_mono j.image_subset
    ((iterate_open x t₀).image_interior_subset _ (mem_image_of_mem _ a))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
