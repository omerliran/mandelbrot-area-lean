module

public import MandelbrotArea.RimReturnGapLeapWidth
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
# The parameter gains allowed at a strongly isolated precritical drop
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

open Rescaling

/-- A large jump relative to every competing preimage gives a deep
critical return whenever the derivative is bounded. -/
public theorem Leap.bound (h : Leap c q (Rescaling.allowance*(2*T^2)))
    (s : c ∉ attracting) (t : 32 ≤ T) (u : ‖dyn c (q+1)‖ ≤ A)
    (l : 23*K*A ≤ T) :
    Contacts.Deep c q K := by
  obtain ⟨_,_,B⟩ := h.disk s t
  have N : NoShort c (q+1) := fun _ _ m ↦ s (mem_iUnion.mpr ⟨_,m⟩)
  intro i a
  have v := B.deep N a u
  have W := (h.expands s t).1
  have V : 0 < A := by linarith only [u,W]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 23*A)
  linarith only [v,mul_le_mul_of_nonneg_right l (norm_nonneg (critical q c))]

/-- Isolating a root more strongly than a fixed threshold excludes
the simultaneous occurrence of a fixed parameter gain and a bounded
derivative at sufficiently late indices if coverage fails. -/
public theorem isolated_gain (s : c ∈ exceptional) (e : ¬Ample c)
    (p : 0 < ε) (a : 0 < A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ q in atTop,
      Leap c q B → 1 < 64*‖dyn c (q+1)‖ ∧
        (‖dyn c (q+1)‖ ≤ A → Contacts.gain c q < ε) := by
  obtain ⟨K,_,h⟩ := Contacts.necessary p
  let T := max 32 (23*K*A)
  have t : 32 ≤ T := le_max_left _ _
  obtain ⟨N,U⟩ := eventually_atTop.mp (h s.2 e a)
  refine ⟨Rescaling.allowance*(2*T^2),?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by
      linarith only [Rescaling.allowance_large]) (by nlinarith only [t])
  filter_upwards [eventually_ge_atTop N] with q l
  intro v
  refine ⟨(v.expands s.2 t).1,?_⟩
  intro b
  by_contra! d
  obtain ⟨o,f⟩ := gap_at_gain s.2 (p.trans_le d)
  apply U (q+1) (by omega) b _ (Contacts.closest c q) o (f.weaken d)
  rw [Nat.add_sub_cancel]
  exact v.bound s.2 t b (le_max_right _ _)

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
