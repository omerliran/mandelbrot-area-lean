module

public import MandelbrotArea.RimReturnGapTimeCap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# Uniform temporal separation along all precritical orbits of bounded derivative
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Spaced (c : ℂ) (n m : ℕ) (T A : ℝ) :=
  ∀ {x : ℂ} {q i j : ℕ}, q ≤ n+1 → (quad c)^[q] x = 0 →
    ‖x‖ ≤ T*‖critical n c‖ → ‖mulAt c x q‖ ≤ A → i < j → j ≤ q →
    ‖(quad c)^[i] x‖ ≤ T*‖critical n c‖ → ‖(quad c)^[j] x‖ ≤ T*‖critical n c‖ →
    n+1 ≤ m*(j-i)

public theorem spaced (s : c ∉ attracting) (t : 1 ≤ T) (d : 1 ≤ D) (a : 1 ≤ A)
    (b : Lower c n T 1 D) (h : ¬Early c n m (8*(D^2*A+1)*T)) : Spaced c n m T A := by
  intro x q i j l z X G u v w r
  by_contra! g
  have R : 1 ≤ D^2*A+1 := le_add_of_nonneg_left (by positivity)
  have H := expansion s t R h (Nat.sub_pos_of_lt u) g w
    (by rwa [← iterate_add_apply,Nat.sub_add_cancel u.le])
  have J := Lower.piece b (k:=0) (q:=q) (by omega)
    (show (quad c)^[0] 0 = 0 from rfl) z X (by rw [norm_zero]; positivity) u.le v w r
  linarith only [H,J,mul_le_mul_of_nonneg_left G (sq_nonneg D)]

variable {P : ℕ → Prop}

public theorem spacing (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T) (a : 1 ≤ A)
    (h : ¬Often P c B Early) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, P n → Shielded c n B → Spaced c n m T A := by
  obtain ⟨D,d,H⟩ := landing s b t (le_refl 1) h
  have V : 1 ≤ 8*(D^2*A+1)*T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_left (by positivity))) t
  obtain ⟨m,p,F⟩ := absent h V
  refine ⟨m,p,?_⟩
  filter_upwards [H,F] with n u v
  exact fun w z ↦ spaced s t d a (u w z) (v w z)

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
