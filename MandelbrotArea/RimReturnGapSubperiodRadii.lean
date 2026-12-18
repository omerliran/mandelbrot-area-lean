module

public import MandelbrotArea.RimReturnGapSubperiodExponential
import Mathlib.Analysis.Complex.Schwarz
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
# A short prefix of the precritical tree controls every fixed multiple of a return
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
namespace Subperiod
open Rescaling Rescaling.Span Rescaling.VisitsAtScale PhaseTube
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem radii (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ i : ℕ, m*(i+1) ≤ n+1 ∧ i < n ∧ ∃ y : ℂ, (quad c)^[i] y = 0 ∧
          ∀ j ≤ n, ∀ z : ℂ, (quad c)^[j] z = 0 → dist y c ≤ C*dist z c := by
  obtain ⟨A,ε,b,_,H⟩ := short m u d v
  have T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ b (n:=2)) u
  have V := one_le_mul_of_one_le_of_one_le Span.scale_one T
  refine ⟨_,V,?_⟩
  intro c s f
  filter_upwards [H s f] with n F
  intro h g
  obtain ⟨i,l,w,r,_⟩ := F h g
  obtain ⟨y,⟨j,e,z⟩,D⟩ := first_root s i
  refine ⟨j,(Nat.mul_le_mul_left m (Nat.succ_le_succ e)).trans l,e.trans_lt w,y,z,?_⟩
  intro x k a Z
  have Q := pow_le_pow_left₀ (norm_nonneg _) r 2
  rw [mul_pow] at Q
  apply D.trans
  rw [mul_assoc scaleCost,mul_assoc (A^2)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Span.scale_one)
  exact Q.trans (mul_le_mul_of_nonneg_left (h _ k _ Z) (sq_nonneg A))

public theorem radii_coverage (m : ℕ) (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k)
    (s : c ∉ attracting)
    (h : ∀ C : ℝ, 1 ≤ C → ∃ᶠ n in atTop, Shielded c n B ∧
      (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) ∧
      ∃ z ∈ zeros c n, ∀ j < n, m*(j+1) ≤ n+1 →
        ∀ y : ℂ, (quad c)^[j] y = 0 → C*dist z c < dist y c) : Ample c := by
  obtain ⟨C,t,H⟩ := radii m u d v
  by_contra f
  obtain ⟨n,⟨b,e,z,⟨i,w,J⟩,g⟩,F⟩ := ((h C t).and_eventually (H s f)).exists
  obtain ⟨j,l,r,y,T,V⟩ := F b e
  exact (g j r l y T).not_ge (V i w z J)

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
