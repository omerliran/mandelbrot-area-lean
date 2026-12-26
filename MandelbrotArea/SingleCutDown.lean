module

public import MandelbrotArea.SingleCutDiagonal
public import MandelbrotArea.SingleCutFixed
public import MandelbrotArea.SingleCutTurn
public import MandelbrotArea.SingleCutLift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Descent of strand edges and transfer of local diagonals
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
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}
  {a₀ : ℝ} {T₀ : ℂ ≃ₜ ℂ}
/-- The cut property is intrinsic to the late strand graphs. There is
no hypothesis on a common lifting region for the edges. -/
public theorem Rays.single_cut (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (j : ℕ) : SingleCut (webGraph m x P β (j+1)) (webGraph m x P β j) (P ∘ quad x) 0 := by
  refine ⟨fun _ _ d => webGraph.back d,fun a e => ?_,fun _ _ d => v.off_injective w p d,
    fun _ _ d => v.down w p d,fun _ _ d => webGraph.lift w d⟩
  exact (pushed_zero x P a).mp (e.trans ((pushed_zero x P 0).mpr rfl))

/-- Only the base-level diagonal property needs to be tested. -/
public theorem Rays.diagonals (v : Rays m x P β) (w : Cycles m x P) (p : 0 < m)
    (u : Diagonals (webGraph m x P β 0) id)
    (j : ℕ) : Diagonals (webGraph m x P β j) (P ∘ quad x)^[j] := by
  induction j with
  | zero => exact u
  | succ j ih =>
    rw [iterate_succ]
    exact (v.single_cut w p j).diagonals (fun _ _ d => webGraph.back d) ih

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
