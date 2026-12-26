module

public import MandelbrotArea.PrimaryMotionGeometry

/-!
# Finite primary disk systems and one closing push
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

/-- Primary disk at label i after u inverse steps. -/
@[expose] public def hole (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (k u i : ℕ) : Set ℂ :=
  piece m x ψ φ s G i (k + turns m i u)

/-- Closed obstacles at one finite stage. -/
@[expose] public def holes (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (k u : ℕ) : Set ℂ :=
  ⋃ i ≤ m, hole m x ψ φ s G k u i

/-- A single closing push in the smallest central disk. -/
public structure MarkedBlock (r : ℝ) (b : Sizes) (m n : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (k : ℕ) (P : ℂ ≃ₜ ℂ) : Prop where
  block : Block r b m n x ψ φ s G k
  pos : 0 < m
  push : Push m x (interior (piece m x ψ φ s G 0 (k+8))) P
  cycle : Cycles m x P
  life : Expires m x P

public lemma turns_bound (p : i ≤ m) (q : u₀ ≤ 8*(m+1)) : turns m i u₀ ≤ 8 := by
  apply Nat.lt_succ_iff.mp
  unfold turns
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos m)]
  split <;> omega

public lemma turns_mono (m i : ℕ) (q : u₀ ≤ t₀) : turns m i u₀ ≤ turns m i t₀ :=
  Nat.div_le_div_right (Nat.add_le_add_right q _)

public lemma turns_full (p : i ≤ m) : turns m i (8*(m+1)) = 8 :=
  le_antisymm (turns_bound p le_rfl) (turns_lower le_rfl _)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
