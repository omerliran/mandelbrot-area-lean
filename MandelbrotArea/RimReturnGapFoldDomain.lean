module

public import MandelbrotArea.RimReturnGapSubperiodRadii
public import MandelbrotArea.FoldVisits
public import MandelbrotArea.DiskSquares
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
# Tracking the radius of a disk over a specified point of the critical orbit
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
namespace FoldScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public structure Domain (c : ℂ) (n i : ℕ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  before : i ≤ n
  ana : AnalyticOnNhd ℂ g Renorm.disk
  inj : InjOn g Renorm.disk
  base : g 0 = critical i c
  maps : ∀ w ∈ Renorm.disk, ‖(quad c)^[n-i] (g w)‖ < R

@[expose] public def weight (c : ℂ) (i : ℕ) (g : ℂ → ℂ) :=
  ‖dyn c i‖ / ‖deriv g 0‖

public lemma start (h : 0 < r) (c : ℂ) (n : ℕ) :
    ∃ g, Domain c n n (‖critical n c‖+r) g ∧ weight c n g = ‖dyn c n‖/r := by
  let g := fun z : ℂ ↦ critical n c + (r:ℂ)*z
  have F : HasDerivAt g (r:ℂ) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)).const_add
      (critical n c))
  refine ⟨g,⟨le_rfl,fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id),
    fun _ _ _ _ e ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')
      (add_left_cancel e),by simp [g],?_⟩,?_⟩
  · intro z m
    rw [Nat.sub_self,iterate_zero_apply]
    apply lt_of_le_of_lt (norm_add_le _ _) (add_lt_add_right _ _)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le]
    exact mul_lt_of_lt_one_right h (mem_ball_zero_iff.mp m)
  rw [weight,F.deriv,Complex.norm_real,Real.norm_of_nonneg h.le]

namespace Domain
variable (dom : Domain c n (i+1) R g)
include dom

public lemma lifted (a : AnalyticOnNhd ℂ f Renorm.disk) (b : f 0 = critical i c)
    (u : InjOn f Renorm.disk) (t : Pointed φ)
    (w : ∀ z ∈ Renorm.disk, quad c (f z) = g (φ z)) : Domain c n i R f := by
  have Y := dom.before
  refine ⟨by omega,a,u,b,?_⟩
  intro z h
  rw [show n-i = n-(i+1)+1 by omega,iterate_succ_apply,w _ h]
  exact dom.maps _ (t.into h)

public lemma step (a : AnalyticOnNhd ℂ f Renorm.disk) (b : f 0 = critical i c)
    (t : Pointed φ) (w : ∀ z ∈ Renorm.disk, quad c (f z) = g (φ z)) :
    2*‖critical i c‖*‖deriv f 0‖ = ‖deriv g 0‖ * ‖deriv φ 0‖ := by
  have r : quad c ∘ f =ᶠ[𝓝 0] g ∘ φ := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z h using w _ h
  have h := r.deriv_eq
  rw [deriv_comp _ (quad_deriv _ _).differentiableAt
      (a _ Charts.center_mem).differentiableAt,
    deriv_comp _ (dom.ana _ (t.into Charts.center_mem)).differentiableAt
      (t.ana _ Charts.center_mem).differentiableAt,
    b,t.zero,(quad_deriv _ _).deriv] at h
  simpa only [norm_mul,Complex.norm_ofNat] using congrArg norm h

end Domain

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
