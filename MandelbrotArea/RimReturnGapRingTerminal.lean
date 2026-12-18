module

public import MandelbrotArea.RimReturnGapRingStep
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
# From a wide annulus to an expanding terminal index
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

/-- A single absolute threshold suffices for every step up to the
cutoff, even if the number of steps is unbounded. -/
public theorem Rate.terminal (h : Rate C) (p : 144 ≤ B) (u : C ≤ B)
    (s : NoShort c k) (l : i < k) (v : Radial c k i B) :
    ∃ j, i ≤ j ∧ j < k ∧ Exterior c k j B ∧
      (i = j ∨ (B*sqsize c c i < 144*sqsize c c j ∧
        B*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖)) := by
  suffices ∀ a : ℕ, ∀ i : ℕ, k-i ≤ a → i < k → Radial c k i B →
      ∃ j, i ≤ j ∧ j < k ∧ Exterior c k j B ∧
        (i = j ∨ (B*sqsize c c i < 144*sqsize c c j ∧
          B*‖dyn c (i+1)‖ ≤ ‖dyn c (j+1)‖)) from this _ _ le_rfl l v
  have o : 0 < B := by linarith only [p]
  have w : C*B ≤ B^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right u o.le
  intro a
  induction a with
  | zero => intro i l g; omega
  | succ a ih =>
    intro i g l v
    rcases h l s (by linarith only [p]) o w v with y|⟨j,r,d,e⟩
    · exact ⟨i,le_rfl,l,y,.inl rfl⟩
    have z := r.lt
    obtain ⟨m,A,F,H,J⟩ := ih j (by omega) r.stop e
    refine ⟨m,z.le.trans A,F,H,.inr ?_⟩
    rcases J with rfl|⟨t,y⟩
    · exact ⟨r.growth,d⟩
    refine ⟨?_,?_⟩
    · linarith only [r.growth,t,mul_le_mul_of_nonneg_right p (show 0 ≤ sqsize c c j by
        unfold sqsize; positivity)]
    exact d.trans ((le_mul_of_one_le_left (norm_nonneg _) (by linarith only [p] : 1 ≤ B)).trans y)

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
