module

public import MandelbrotArea.RimReturnGapVisitCenter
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
# Separation with the derivative at the later contact only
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma inverse (s : c ∉ attracting) (p : 0 < ρ)
    (h : InjOn ((quad c)^[j]) (ball c ρ)) :
    Backward.Inverse c (critical j c) c j (ρ*‖dyn c j‖/4) := by
  let R := ρ*‖dyn c j‖/4
  have k : 0 < ‖dyn c j‖ := norm_pos_iff.mpr (no_short_of_out s j).nonzero
  have t : 0 < R := by unfold R; positivity
  let Z := fun z : ℂ ↦ c+(ρ:ℂ)*z
  have a : AnalyticOnNhd ℂ Z univ := fun _ _ ↦ analyticAt_const.add
    (analyticAt_const.mul analyticAt_id)
  have y : Z 0 = c := by simp [Z]
  have u (w) (e : w ∈ Renorm.disk) : Z w ∈ ball c ρ := by
    unfold Z
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp e)
  let F := (quad c)^[j] ∘ Z
  have V : AnalyticOnNhd ℂ F Renorm.disk := fun _ _ ↦
    (iterate_entire c j _ (mem_univ _)).comp (a _ (mem_univ _))
  have J : InjOn F Renorm.disk := fun _ b _ e z ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
      (add_left_cancel (h (u _ b) (u _ e) z))
  let G := fun z : ℂ ↦ critical j c + (R:ℂ)*z
  have W : F 0 = critical j c := by rw [show F 0 = (quad c)^[j] (Z 0) from rfl,y,critical_eq]
  have M : MapsTo G Renorm.disk (F '' Renorm.disk) := by
    have U : HasDerivAt Z (ρ:ℂ) 0 := by
      simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (ρ:ℂ)).const_add c)
    have X : ‖deriv F 0‖ = ρ*‖dyn c j‖ := by
      rw [show deriv F 0 = _ from ((state c (Z 0) j).2.comp 0 U).deriv,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,y,mul_comm]
      rfl
    intro z e
    apply koebe_quarter V J
    unfold G
    rw [mem_ball,W,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg t.le,X]
    exact mul_lt_of_lt_one_right t (mem_ball_zero_iff.mp e)
  let Q := invFunOn F Renorm.disk
  have D : DiskMap F (F '' Renorm.disk) :=
    DiskMap.of_bij V ⟨mapsTo_image _ _,J,surjOn_image _ _⟩
  refine ⟨Z ∘ Q ∘ G,⟨t,?_,?_⟩,?_⟩
  · intro z e
    have A : AnalyticAt ℂ G z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (a _ (mem_univ _)).comp ((D.inverse _ (M e)).comp A)
  · exact fun _ e ↦ (invFunOn_pos (M e)).2
  have q : Q (critical j c) = 0 := by simpa only [W] using D.bij.invOn_invFunOn.1 origin
  rw [comp_apply,comp_apply,show G 0 = critical j c by simp [G],q,y]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
