module

public import MandelbrotArea.DirectRadius
public import MandelbrotArea.StringEnergy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The chain of disks through both the critical orbit and a preimage of zero
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Rigidity.Moving

@[expose] public def images (c : ℂ) (g : ℂ → ℂ) (j : ℕ) := (quad c)^[j] ∘ g

public theorem Chart.string (h : Chart c R i f g) : StringOfDisks c i (images c g) := by
  refine ⟨fun j _ z l ↦ (iterate_entire c j _ (mem_univ _)).comp (h.source.ana z l),
    ?_,fun _ _ _ _ ↦ (iterate_succ_apply' _ _ _), (h.solves _ Charts.center_mem).trans h.base⟩
  intro j l x u y v k
  have t : (quad c)^[i] (g x) = (quad c)^[i] (g y) := by
    change (quad c)^[j] (g x) = (quad c)^[j] (g y) at k
    rw [← Nat.sub_add_cancel l,iterate_add_apply,k,iterate_add_apply]
  rw [h.solves _ u,h.solves _ v] at t
  exact h.target.inj u v t

public lemma Chart.last (h : Chart c R i f g) : Moving.scale (images c g) i ≤ 2048 * R := by
  have e : images c g i =ᶠ[𝓝 0] f := by
    filter_upwards [isOpen_ball.eventually_mem Charts.center_mem] with z l using h.solves z l
  rw [Moving.scale,e.deriv_eq]
  have b := slope_bound h.target h.bound (show ‖(0:ℂ)‖ < 1 by simp)
  rw [norm_zero] at b
  linarith only [b]

public lemma Visit.marked_image (h : Visit c R τ i f g v) (j : ℕ) :
    images c g j v = critical j c ∧
    ‖deriv (images c g j) v‖ = ‖dyn c j‖ * ‖deriv g v‖ := by
  constructor
  · rw [images,comp_apply,h.here,critical_eq]
  rw [images,deriv_comp _ (state c (g v) j).2.differentiableAt
    (h.chart.source.ana v h.inside).differentiableAt,(state _ _ _).2.deriv,h.here,norm_mul]
  rfl

variable {G : ℕ → ℂ → ℂ}

@[expose] public def dilate (G : ℕ → ℂ → ℂ) (r : ℝ) (j : ℕ) := G j ∘ fun z : ℂ ↦ r * z

public lemma dial (p : 0 < r) (l : r ≤ 1) :
    MapsTo (fun z : ℂ ↦ r*z) disk disk := by
  intro z m
  apply mem_ball_zero_iff.mpr
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)).trans_le l

public lemma smaller_string (h : StringOfDisks c i G) (p : 0 < r) (l : r ≤ 1) :
    StringOfDisks c i (dilate G r) := by
  have j := dial p l
  refine ⟨fun k e _ u ↦ (h.hol k e _ (j u)).comp (analyticAt_const.mul analyticAt_id),
    fun k e _ a _ b d ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
      (h.inj k e (j a) (j b) d),fun k e _ u ↦ h.step k e _ (j u),?_⟩
  rw [dilate,comp_apply,mul_zero,h.final]

public lemma smaller_scale (h : StringOfDisks c i G) (p : 0 < r) (l : j ≤ i) :
    Moving.scale (dilate G r) j = r * Moving.scale G j := by
  have a := (h.hol j l (r*0) (by simpa using Charts.center_mem)).differentiableAt.hasDerivAt
  have b := a.comp 0 ((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ))
  rw [Moving.scale,dilate,b.deriv,mul_zero,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le,
    mul_comm,Moving.scale]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
