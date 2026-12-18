module

public import MandelbrotArea.RimReturnGapFoldDomain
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
# One pullback with its exact effect on the normalized radius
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

namespace Domain

public lemma positive (dom : Domain c n i R g) : 0 < ‖deriv g 0‖ :=
  norm_pos_iff.mpr (dom.inj.deriv_ne_zero isOpen_ball Charts.center_mem
    (dom.ana _ Charts.center_mem))

variable (dom : Domain c n (i+1) R g)
include dom

public lemma equation : g 0 = quad c (critical i c) := by
  rw [dom.base,critical_eq,iterate_succ_apply',← critical_eq]

public lemma ordinary (s : c ∉ attracting) (d : c ∉ g '' Renorm.disk) :
    ∃ f, Domain c n i R f ∧ weight c i f = weight c (i+1) g := by
  obtain ⟨f,a,b,w⟩ := ReturnJet.root_chart dom.ana dom.equation
    (fun z m e ↦ d ⟨z,m,sub_eq_zero.mp e⟩)
  have t : Pointed id := ⟨analyticOnNhd_id,mapsTo_id _,rfl⟩
  have v := dom.lifted a b (fun _ p _ q h ↦ dom.inj p q (by rw [← w _ p,← w _ q,h])) t w
  have r := dom.step a b t w
  rw [deriv_id,norm_one,mul_one] at r
  refine ⟨_,v,?_⟩
  rw [weight,weight,Rescaling.critical_step,← r]
  have X := norm_pos_iff.mpr (LocalSize.no_zero s i)
  field_simp

public lemma branched (s : c ∉ attracting) (h : c ∈ g '' Renorm.disk) :
    ∃ f w, Domain c n i R f ∧ w ∈ Renorm.disk ∧ g (w^2) = c ∧
      weight c i f * (2*‖w‖) = weight c (i+1) g * (1+‖w‖^2) := by
  obtain ⟨v,hv,b⟩ := h
  obtain ⟨a,d⟩ := Recurrence.turn dom.ana dom.inj hv
  let Y := fun z ↦ g (mobius v z) - c
  have l : AnalyticOnNhd ℂ Y Renorm.disk := a.fun_sub analyticOnNhd_const
  have e : InjOn Y Renorm.disk := fun _ p _ q t ↦ d p q (sub_left_inj.mp t)
  obtain ⟨φ,y,_,t⟩ := square_chart l e (by simp [Y,b])
  have Y₀ : critical i c ∈ squarePre (Y '' Renorm.disk) :=
    ⟨v,hv,by rw [show Y v = _ - _ from rfl,mobius_self,dom.equation,quad,add_sub_cancel_right]⟩
  obtain ⟨w,j,q⟩ := y.bij.surjOn Y₀
  have u : w^2 = v := by
    apply e (disk_square j) hv
    rw [← t _ j,q,show Y v = _ - _ from rfl,mobius_self,dom.equation,quad,add_sub_cancel_right]
  subst v
  let f := φ ∘ mobius w
  obtain ⟨x,x'⟩ := Recurrence.turn y.analytic y.bij.injOn j
  have W (a) (k : a ∈ Renorm.disk) : quad c (f a) = g (Punctured.square w a) := by
    rw [show f a = φ _ from rfl,quad,t _ (mapsTo_mobius (mem_ball_zero_iff.mp j) k),
      show Y _ = _ - _ from rfl,sub_add_cancel,Punctured.square]
  have B₀ : f 0 = critical i c := by rw [show f 0 = φ _ from rfl,mobius_zero,q]
  have r := square_map (mem_ball_zero_iff.mp j)
  have Z := dom.lifted x B₀ x' r W
  refine ⟨_,_,Z,j,b,?_⟩
  have P := dom.step x B₀ r W
  rw [square_deriv (mem_ball_zero_iff.mp j),← mul_div_assoc,eq_div_iff (by positivity)] at P
  have X := norm_pos_iff.mpr (LocalSize.no_zero s i)
  have A := dom.positive
  have D := Z.positive
  rw [weight,weight,Rescaling.critical_step]
  field_simp
  linarith only [congrArg (‖dyn c i‖*·) P]

end Domain

end FoldScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
