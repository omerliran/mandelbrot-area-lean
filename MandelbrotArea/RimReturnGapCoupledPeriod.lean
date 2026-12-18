module

public import MandelbrotArea.RimReturnGapCoupledLate
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A near-parabolic period forced by repeated earlier agreement
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Coupled
open Rescaling Rescaling.Span
variable {θ σ μ δ : ℝ}

/-- If the agreement happens at bounded critical scale, an arbitrarily
small derivative occurs at that scale. -/
public theorem small (s : c ∉ attracting) (f : ¬Ample c) (p : 0 < δ)
    (u : 1 ≤ T) (a : 0 < η) (b : η < 1) (v : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → Meets c k L η T δ →
      ∃ j ≤ k, Rotor.Witness c j L (T^2) ε := by
  filter_upwards [loss s f p u a b v] with k H
  rintro n L h ⟨x,y,j,d,M,l,q,e⟩
  refine ⟨j+1,l,(H h d M l q e).le,?_⟩
  rw [square_distance]
  apply (pow_le_pow_left₀ (norm_nonneg _) q 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right v.le) (sq_nonneg _)

/-- A repeated earlier meeting yields either coverage or nearly
translating short periods, on a single fixed disk independent of
the required complex accuracy. -/
public theorem period (s : InfiniteReturns c) (p : 0 < δ)
    (u : 1 ≤ T) (a : 0 < η) (b : η < 1)
    (H : ∃ᶠ k in atTop, ∃ n L, Guided c n k L η ∧ Meets c k L η T δ) :
    Ample c ∨ ∃ κ α : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ n L,
        Meets c k L η T δ ∧ Guided c n k L η ∧ ∃ i m,
          Rotor.Translation c k i m L (T^2+1) κ η ε α := by
  by_cases f : Ample c
  · exact Or.inl f
  right
  apply Rotor.parabolic (V:=fun _ k L ↦ Meets c k L η T δ) (one_le_pow₀ u) s
  intro ε v _
  apply (H.and_eventually (small s.exceptional_mem.2 f p u a b v)).mono
  rintro k ⟨⟨n,L,h,q⟩,D⟩
  obtain ⟨j,l,Y⟩ := D h q
  exact ⟨n,L,q,h,j,l.trans (Nat.le_succ _),Y⟩

end Coupled

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
