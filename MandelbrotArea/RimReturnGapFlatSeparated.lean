module

public import MandelbrotArea.RimReturnGapFlatCriterion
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
# Large suffix records separate all previous sign contacts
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
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem separated (b : 1 ≤ A) (t : 1 ≤ B) (η : ℝ) :
    ∃ T C : ℝ, 1 ≤ T ∧ 1 ≤ C ∧ ∀ {c a x : ℂ} {n k i j : ℕ} {L R r D : ℝ} {Y : ℂ → ℂ},
      InfiniteReturns c → Scene c n k L η A R Y →
      0 < D → r+D ≤ R → r ≤ B*D → dist a c+D ≤ r → dist x c+D ≤ r →
      j < i → i < k → Suffix c k i 1 → T*L < ‖critical i c‖ →
      critical j a = -(quad a)^[j] (Y a) → critical i x = -(quad x)^[i] (Y x) →
      D ≤ C*dist x a := by
  let δ := 1/(4*B)
  let d := width A B
  let U := separationCost A (2*B)
  have o := one_pos.trans_le t
  have p : 0 < δ := by unfold δ;positivity
  have v : 2*δ ≤ 1 := by unfold δ;field_simp;linarith only [t]
  have y : 0 < d := width_pos b
  have w : d ≤ 1 := width_le b
  have u : 1 ≤ U := separationCost_one b
  obtain ⟨T,a₀,H⟩ := criterion b t η p v y
  obtain ⟨S,b₀,F⟩ := criterion b t η p v one_pos
  refine ⟨max T S,4*U/d,a₀.trans (le_max_left _ _),
    (le_div_iff₀ y).mpr (by linarith only [w,u]),?_⟩
  intro c a x n k i j L R r D Y s h q V g l m J I Z N e f
  have O : Core c R r D (2*B) := ⟨q,by linarith only [V],by linarith only [g]⟩
  have G : (1+2*δ)*dist x c < r := by
    have P := mul_le_mul_of_nonneg_left (show dist x c ≤ B*D by linarith only [m,g,q]) p.le
    rw [show δ*(B*D)=D/4 by unfold δ;field_simp] at P
    linarith only [m,P,q]
  have A₀ : a ∈ ball c R := mem_ball.mpr (by linarith only [l,V,q])
  have X₀ : x ∈ ball c R := mem_ball.mpr (by linarith only [m,V,q])
  have E : (quad x)^[i] (Y x) = -critical i x := by rw [f,neg_neg]
  have L₀ := h.guided.pos
  by_cases W : Close c k R r Y
  · obtain ⟨X,Q,P,Y₀⟩ := confluence h A₀ J I e
    by_contra! R₀
    rw [div_mul_eq_mul_div,div_lt_iff₀ y] at R₀
    have θ := h.motion W O l Q P w
      (show 4*U*dist x a ≤ d*D by linarith only [R₀])
    have Y₀' := (Y₀ x X₀).trans E
    exact H h (no_short s _) (h.vacant s.exceptional_mem.2 q V t g (.inl rfl)) I Z
      ((mul_le_mul_of_nonneg_right (le_max_left T S) L₀.le).trans_lt N) G θ Y₀'
  exact False.elim (F h (no_short s _) (h.vacant s.exceptional_mem.2 q V t g (.inr ⟨rfl,W⟩))
    I Z ((mul_le_mul_of_nonneg_right (le_max_right T S) L₀.le).trans_lt N) G
    (by rw [one_mul] : dist (Y x) x ≤ 1*dist (Y x) x) E)

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
