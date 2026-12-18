module

public import MandelbrotArea.RimReturnGapFactorThin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A first entrance at a prescribed comparison factor greater than one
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Factor
open Extension
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem entry (t : 1 ≤ T) (a : 1 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c y : ℂ} {n k : ℕ} {L η r : ℝ},
      InfiniteReturns c → Guided c n k L η → Marked c y k L T →
      L ≤ 2*r → r ≤ T*L → (∃ j < k, ‖(quad c)^[j] y‖ ≤ r) →
      ∃ i < k, ‖(quad c)^[i] y‖ ≤ B*r ∧
        (∀ j < i, ‖(quad c)^[i] y‖ < ‖(quad c)^[j] y‖) ∧ ε ≤ ‖dyn c i‖*L := by
  classical
  let α := min (1/2) ((B-1)/2)
  have A : 0 < α := lt_min (by norm_num) (by linarith only [a])
  have V : α ≤ 1/2 := min_le_left _ _
  have W : α ≤ (B-1)/2 := min_le_right _ _
  obtain ⟨θ,v,G⟩ := absent t A V
  have q := cost_pos t
  let ε := min 1 (θ/cost T)
  have b : 0 < ε := by unfold ε; positivity
  have e : ε ≤ 1 := min_le_left _ _
  have M : cost T*ε ≤ θ := (le_div_iff₀' q).mp (min_le_right _ _)
  refine ⟨ε,b,?_⟩
  intro c y n k L η r s H h L₀ R₀ J
  obtain ⟨z,w,C⟩ := G H s L₀ R₀
  have p := H.pos
  have P : 0 < r := by linarith only [L₀,p]
  have i : 1 ≤ 1+z*α := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans w.1) A.le)
  have j : 1+z*α ≤ B := by linarith only [W,mul_le_mul_of_nonneg_right w.2 A.le]
  have l : 1+z*α ≤ 2 := by linarith only [V,mul_le_mul_of_nonneg_right w.2 A.le]
  let R := Real.sqrt (1+z*α)*r
  have E : R^2 = (1+z*α)*r^2 := by unfold R;rw [mul_pow,Real.sq_sqrt (zero_le_one.trans i)]
  have Y : 0 < R := by have := one_pos.trans_le i;unfold R;positivity
  have R₁ : r ≤ R := le_of_sq_le_sq (by rw [E];exact le_mul_of_one_le_left (sq_nonneg r) i) Y.le
  have R₂ : R ≤ B*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [E,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [a,j]) (sq_nonneg r)
  have R₃ : R ≤ 2*T*L := by
    have K : R ≤ 2*r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [E,mul_pow]
      exact mul_le_mul_of_nonneg_right (by linarith only [l]) (sq_nonneg r)
    linarith only [K,R₀]
  have Z : ∃ j < k, ‖(quad c)^[j] y‖ ≤ R := by
    obtain ⟨j,v,d⟩ := J
    exact ⟨j,v,d.trans R₁⟩
  let m := Nat.find Z
  obtain ⟨m₀,m₁⟩ := Nat.find_spec Z
  have O (j) (u : j < m) : R < ‖(quad c)^[j] y‖ :=
    lt_of_not_ge (fun v ↦ Nat.find_min Z u ⟨u.trans m₀,v⟩)
  refine ⟨m,m₀,m₁.trans R₂,fun j u ↦ m₁.trans_lt (O _ u),?_⟩
  by_contra! F
  apply C (m+1) (by unfold m;omega)
  rw [← E]
  exact (h.radial t p m₀.le R₃ m₁ b e F.le
    (thin h t s p b m₀ m₁ (fun j v ↦ (O j v).le) Y R₃ F.le)).mono M

end Factor

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
