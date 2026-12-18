module

public import MandelbrotArea.RimReturnGapSubperiodReflect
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
# Bisecting a return period with a nearby earlier visit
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

public theorem half (b : 1 ≤ A) (t : 1 ≤ T) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ A → ¬Contacts.Deep c n T →
        ∃ j : ℕ, 2*(j+1) ≤ n+1 ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          ε ≤ ‖dyn c (j+1)‖ := by
  obtain ⟨L,ε,q,p,H⟩ := retained
  let U := max (L*T) (2*A*(L*T)^2/ε+2)
  have Z := one_le_mul_of_one_le_of_one_le q t
  have u : 1 ≤ U := Z.trans (le_max_left _ _)
  have V := one_pos.trans_le u
  refine ⟨L*U,ε,one_le_mul_of_one_le_of_one_le q u,p,?_⟩
  intro c n s d e
  have o := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have t₀ := one_pos.trans_le t
  unfold Contacts.Deep at e
  push Not at e
  obtain ⟨x,l,w⟩ := e
  obtain ⟨i,g,r,k⟩ := H s (by positivity : 0 < T*‖critical n c‖) ⟨x,l,w.le⟩
  rw [← mul_assoc] at r
  obtain ⟨j,m,v⟩ := reflection s g p (one_pos.trans_le b) Z r k d
  have M : ∃ a < min i j + 1, ‖critical a c‖ ≤ U*‖critical n c‖ := by
    rcases le_total i j with y|y
    · exact ⟨i,by omega,r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) o.le)⟩
    exact ⟨j,by omega,v.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) o.le)⟩
  obtain ⟨a,F,G,J⟩ := H s (by positivity) M
  exact ⟨a,by omega,by rwa [mul_assoc],J⟩

public lemma inherited (h : Shielded c n B) (i : j ≤ n)
    (w : ‖critical j c‖ ≤ C*‖critical n c‖) :
    Shielded c j (C^2*B) := by
  intro m e x d
  have G := pow_le_pow_left₀ (norm_nonneg _) w 2
  rw [mul_pow] at G
  exact G.trans ((mul_le_mul_of_nonneg_left (h _ (e.trans i) _ d) (sq_nonneg C)).trans_eq
    (mul_assoc _ _ _).symm)

public theorem bisect (u : 1 ≤ B) (d : 0 < δ) (v : 0 < k) :
    ∃ C ε : ℝ, 1 ≤ C ∧ 0 < ε ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, Shielded c n B →
        (1+δ)*proximity c (k*(n+1)-1) ≤ proximity c (n-1) →
        ∃ j : ℕ, 2*(j+1) ≤ n+1 ∧ ‖critical j c‖ ≤ C*‖critical n c‖ ∧
          ε ≤ ‖dyn c (j+1)‖ := by
  have z : 1 ≤ 256*scaleCost*B^2 :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) Span.scale_one) (one_le_pow₀ u)
  obtain ⟨T,w,F⟩ := Powers.multiples v z d
  obtain ⟨C,ε,b,p,H⟩ := half z w
  refine ⟨C,ε,b,p,?_⟩
  intro c s f
  filter_upwards [F s f] with n E
  intro h g
  have Z := shielded_slope s u h
  exact H s Z fun e ↦ (E e Z).not_ge g

end Subperiod
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
