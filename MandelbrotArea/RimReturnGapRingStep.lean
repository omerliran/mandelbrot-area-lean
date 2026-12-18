module

public import MandelbrotArea.RimReturnGapRingJump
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
# Dichotomy and persistence of a sufficiently wide critical annulus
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

/-- Every precritical point of positive order below k-i lies outside
the outer radius, after taking the first quadratic step. -/
@[expose] public def Exterior (c : ℂ) (k i : ℕ) (B : ℝ) :=
  ∀ m < k-i-1, ∀ z, (quad c)^[m] z = 0 → B^2*sqsize c c i < dist z c

@[expose] public def Rate (C : ℝ) :=
  ∀ {c : ℂ} {k i : ℕ} {K B : ℝ}, i < k → NoShort c k → 32 ≤ K → 0 < B →
    C*K ≤ B^2 → Radial c k i B →
    Exterior c k i B ∨
    ∃ j, Jump c c k K i j ∧ K*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖ ∧ Radial c k j K

public theorem rate : ∃ C : ℝ, 144 ≤ C ∧ Rate C := by
  obtain ⟨A,t,H⟩ := extraction
  refine ⟨144*A,by linarith only [t],?_⟩
  intro c k i K B l s r p u v
  have x : 0 < sqsize c c i := by
    rw [sqsize,← critical_eq]
    apply sq_pos_of_ne_zero
    intro e
    have U := (s.weaken (show i+1 ≤ k by omega)).nonzero
    rw [dyn_succ,norm_eq_zero.mp e] at U
    simp at U
  have h := v.square p
  have d : 128*K ≤ A*(128*K) := le_mul_of_one_le_left (by linarith only [r]) t
  have w : A*(128*K) ≤ B^2 := by
    linarith only [u,mul_pos (one_pos.trans_le t) (show 0 < K by linarith only [r])]
  rcases H (B:=128*K) (by linarith only [r]) x (h.weaken x w) with e|⟨q,b,y⟩
  · left
    intro m a z j
    refine (h _ a _ j).resolve_left fun F ↦ ?_
    have L : 1 ≤ A*(128*K) := by linarith only [d,r]
    have P : dist z c ≤ B^2*dist z c :=
      le_mul_of_one_le_left dist_nonneg (L.trans w)
    exact (e _ a _ j).not_ge ((P.trans F.le).trans (le_mul_of_one_le_left x.le L))
  exact .inr ⟨_,(h.weaken x (d.trans w)).jump y s rfl r⟩

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
