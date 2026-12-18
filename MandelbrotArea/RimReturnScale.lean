module

public import MandelbrotArea.RimReturnUniform
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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
# Uniform coordinates in a scaled neighborhood of a connected set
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

namespace Shape

variable {U V W H P Q : Set ℂ}

public theorem scale (e : 0 < ε) :
    ∃ α r : ℝ, 0 < α ∧ α < 1 ∧ r < 1 ∧
      ∀ {c : ℂ} {R : ℝ} {U : Set ℂ} {x}, 0 < R → IsPreconnected U → 0 ∈ U →
      U ⊆ closedBall 0 (256*R) → x ∈ U →
      ∃ F f v, Chart c R 0 F F ∧ Chart c R 0 f f ∧ f '' disk ⊆ F '' ball 0 α ∧
        ‖v‖ ≤ r ∧ f v = x ∧ MapsTo F disk (tube U (ε*R)) := by
  obtain ⟨r,⟨u,l⟩,w⟩ := uniform e
  obtain ⟨α,t,q⟩ := exists_between l
  have b := u.trans t
  refine ⟨α,r/α,b,q,(div_lt_one b).mpr t,?_⟩
  intro c R U x p h m k a
  let V : Set ℂ := (fun z ↦ z/(R:ℂ)) '' U
  have d := Complex.ofReal_ne_zero.mpr p.ne'
  have Y : IsPreconnected V := h.image _
    (continuous_id.div_const (R:ℂ)).continuousOn
  have J : (0:ℂ) ∈ V := ⟨0,m,zero_div _⟩
  have D : V ⊆ closedBall 0 256 := by
    rintro _ ⟨z,j,rfl⟩
    apply mem_closedBall_zero_iff.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
    exact mem_closedBall_zero_iff.mp (k j)
  obtain ⟨G,g,y,j,z,H,N⟩ := w Y J D (mem_image_of_mem _ a)
  let F := linear R ∘ G
  have M : Sheet F := by
    refine ⟨fun _ a₀ ↦ analyticAt_const.mul (g.ana _ a₀),?_⟩
    exact fun _ l₀ _ v f ↦ g.inj l₀ v (mul_left_cancel₀ d f)
  have A : Chart c R 0 F F := by
    refine ⟨M,by simp [F,y,linear],?_,M,fun _ _ ↦ rfl⟩
    intro z a₀
    change linear R (G z) ∈ _
    rw [mem_ball_zero_iff,norm_linear p,mul_comm]
    exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp (j a₀).2) p
  refine ⟨_,_,z/(α:ℂ),A,(narrow A b q).1,(narrow A b q).2,?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le]
    exact div_le_div_of_nonneg_right (mem_ball_zero_iff.mp H).le b.le
  · rw [comp_apply,linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.ne')]
    change (R:ℂ) * G z = x
    rw [N,mul_div_cancel₀ _ d]
  intro y₀ l₀
  obtain ⟨_,⟨w₀,w₁,rfl⟩,w₂⟩ := (j l₀).1
  refine ⟨w₀,w₁,?_⟩
  have W : F y₀ - w₀ = (R:ℂ)*(G y₀ - w₀/(R:ℂ)) := by
    rw [mul_sub,mul_div_cancel₀ _ d]
    rfl
  rw [dist_eq_norm,W,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,← dist_eq_norm,mul_comm]
  exact mul_lt_mul_of_pos_right w₂ p

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
