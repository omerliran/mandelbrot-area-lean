module

public import MandelbrotArea.RimReturnGapRotorModel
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
# A near-parabolic period whenever a small derivative recurs at fixed scale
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

namespace Rotor
variable {θ ν μ : ℝ}

public lemma Balanced.mono (h : Balanced c k i m L T κ θ α)
    (v : θ ≤ ε) : Balanced c k i m L T κ ε α := by
  refine ⟨h.start,h.stop,h.bound,h.label,h.point,h.low.trans v,h.move,
    h.upper.trans ?_,h.lower.trans ?_,h.inverse⟩
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl v) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl v) (norm_nonneg _)

/-- The complex derivative itself is near one. The displacement is
also bounded below at the moving scale. The orbit point need not
be fixed by the short return. -/
public structure Translation (c : ℂ) (k i m : ℕ) (L T κ η ε α : ℝ) : Prop
    extends Balanced c k i m L T κ ε α where
  derivative : dist (mulAt c (critical m c) (i-m)) 1 < ε
  moves : ‖dyn c m‖*L^2 ≤ 2*barrier η*dist (critical i c) (critical m c)

/-- At a fixed chart parameter the modulus estimate strengthens
to a complex estimate with a disk still independent of accuracy. -/
public theorem parabolic (s : 1 ≤ T) (S : InfiniteReturns c)
    {V : ℕ → ℕ → ℝ → Prop}
    (w : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ᶠ k in atTop, ∃ n L,
      V n k L ∧ Guided c n k L η ∧ ∃ j ≤ k+1, Witness c j L T d) :
    ∃ κ α : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ᶠ k in atTop, ∃ n L,
        V n k L ∧ Guided c n k L η ∧ ∃ i m, Translation c k i m L (T+1) κ η ε α := by
  let U := fun n k L x ↦ x = η ∧ V n k L
  have W : ∀ d : ℝ, 0 < d → d ≤ 1 → ∃ᶠ k in atTop, ∃ n L x,
      U n k L x ∧ Guided c n k L x ∧ ∃ j ≤ k+1, Witness c j L T d := by
    intro d p q
    apply (w d p q).mono
    rintro k ⟨n,L,a,h⟩
    exact ⟨n,L,η,⟨rfl,a⟩,h⟩
  obtain ⟨κ,α,p,q,a,b,M⟩ := regular s S W
  refine ⟨κ,α,p,q,a,b,?_⟩
  intro ε r
  obtain ⟨θ,t,u,v,D⟩ := direction (T+1) η a r
  apply (M θ t u).mono
  rintro k ⟨n,L,x,⟨rfl,A⟩,h,i,m,B⟩
  obtain ⟨X,Y⟩ := D S h B
  exact ⟨n,L,A,h,i,m,B.mono v,X,Y⟩

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
