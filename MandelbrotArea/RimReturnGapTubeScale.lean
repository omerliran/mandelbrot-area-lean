module

public import MandelbrotArea.RimReturnGapTubeOrder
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
# A derivative estimate at any suffix record on the preimage scale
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Scale (c : ℂ) (k : ℕ) (d K B : ℝ) : Prop where
  pos : 0 < d
  cost : 1 ≤ K
  bound : 1 ≤ B
  safe : ∀ z ∈ zeros c k, d ≤ K*dist z c
  last : ‖critical k c‖^2 ≤ B*d

namespace Scale
variable (base : Scale c k d K B)
include base

public lemma floor (s : c ∉ attracting) (l : i ≤ k) :
    32*(Real.sqrt d/(32*(K*scaleCost))) ≤ ‖critical i c‖ := by
  have u := one_le_mul_of_one_le_of_one_le base.cost Span.scale_one
  have t := one_pos.trans_le u
  have p := base.pos
  obtain ⟨x,⟨j,a,b⟩,e⟩ := first_root s i
  have M : d ≤ (K*scaleCost)^2 * ‖critical i c‖^2 := by
    apply (base.safe x ⟨j,by omega,b⟩).trans
    exact (mul_le_mul_of_nonneg_left e (zero_le_one.trans base.cost)).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (le_self_pow₀ u (by decide : 2 ≠ 0)) (sq_nonneg _))
  have J : Real.sqrt d ≤ K*scaleCost * ‖critical i c‖ :=
    le_of_sq_le_sq (by rwa [Real.sq_sqrt p.le,mul_pow]) (by positivity)
  field_simp
  exact (div_le_iff₀' t).mpr J

public lemma slope (s : c ∉ attracting) (l : i ≤ k)
    (z : ‖critical i c‖^2 ≤ T*d) :
    Real.sqrt d * ‖dyn c i‖ ≤ 128*(K*scaleCost)*K*T := by
  have v := one_pos.trans_le base.cost
  have u := one_pos.trans_le Span.scale_one
  have p := base.pos
  have J := reciprocal_slope (show 0 < Real.sqrt d/(32*(K*scaleCost)) by positivity)
    (div_pos p v) (fun _ e ↦ base.floor s (e.trans l)) (i:=i)
    (fun _ m y ↦ (mem_ball.mp m).not_ge ((div_le_iff₀' v).mpr (base.safe _ ⟨_,l,y⟩)))
  have Q := J.trans (mul_le_mul_of_nonneg_left z (by norm_num))
  field_simp at Q
  linarith only [Q]


public lemma suffix (s : c ∉ attracting) (l : i < k) (z : Suffix c k i 1) :
    ‖dyn c i‖^2*d ≤ (10^120 * (128*(K*scaleCost)*K*B))^2 := by
  have p := base.pos
  have h : Real.sqrt d * ‖dyn c i‖ ≤ 10^120 * (128*(K*scaleCost)*K*B) := by
    rcases lt_or_ge (10^60 * ‖critical k c‖) ‖critical i c‖ with q|q
    · have g : NoShort c k := fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩)
      linarith only [base.slope s le_rfl base.last,
        mul_le_mul_of_nonneg_left (z.derivative g l q) (Real.sqrt_nonneg d),
        mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg (dyn c k))]
    have J : ‖critical i c‖^2 ≤ (10^120*B)*d := by
      linarith only [pow_le_pow_left₀ (norm_nonneg _) q 2,base.last]
    linarith only [base.slope s l.le J]
  have o := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow,Real.sq_sqrt p.le,mul_comm d] at o

end Scale

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
