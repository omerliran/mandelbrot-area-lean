module

public import MandelbrotArea.SurgeryVariableDiskPace
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform moment bounds under a subquadratic product of time and inverse derivative losses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep
open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix

public theorem paced_mass (a : 0 < A) (b : 0 < B)
    (v : 0 ≤ ξ) (e : ξ ≤ 2) (w : 0 ≤ ω) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {d : ℝ} {I : Finset ℕ},
      c ∉ attracting → Pace c n B ξ → Slope c n A ω →
      (∀ i ∈ I, i < n ∧ d ≤ stretch c n i ∧ stretch c n i < d+1) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ M*Real.exp ((ξ+ω)*d) := by
  obtain ⟨C,p,F⟩ := paced_count
  have z : 0 < 1-Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let M := B*Real.exp 4*C*A*Real.exp ω/(1-Real.exp (-1))
  refine ⟨M,by unfold M; positivity,?_⟩
  intro c n d I s h u l
  let D := (A*Real.exp (ω*(d+1)))⁻¹
  have o : 0 < D := by unfold D; positivity
  have G (i) (r : i ∈ I) : D ≤ ‖dyn c (i+1)‖ := by
    have q := norm_pos_iff.mpr (no_short_of_out s (i+1)).nonzero
    have y := (u i (l i r).1).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (l i r).2.2.le w)) a.le)
    rw [← inv_le_inv₀ q o]
    unfold D
    rwa [inv_inv]
  by_contra! H
  have E : M*Real.exp ((ξ+ω)*d) =
      B*Real.exp 4*C*Real.exp (ξ*d)/(D*(1-Real.exp (-1))) := by
    unfold M D
    rw [add_mul,mul_add,mul_one,Real.exp_add,Real.exp_add]
    field_simp
  rw [E] at H
  obtain ⟨t,_,J,j,r,m⟩ := band o (by positivity) (show (0:ℝ) < 1 from one_pos) le_rfl G H
  rw [sub_self,zero_mul,Real.exp_zero,mul_one] at m
  apply m.not_ge
  apply F s b v e h (show 0 < D*Real.exp t by positivity)
  intro i k
  obtain ⟨f,g,y⟩ := l i (j k)
  refine ⟨f,g,y,(r i k).1,?_⟩
  apply (r i k).2.le.trans
  rw [Real.exp_add,← mul_assoc,mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (show Real.exp 1 ≤ 16 by linarith only [Real.exp_one_lt_three]) (by positivity)

public theorem paced_reserve (a : 0 < A) (b : 0 < B)
    (v : 0 ≤ ξ) (w : 0 ≤ ω) (y : ξ+ω < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Contacts.Deep c n 1 →
      Pace c n B ξ → Slope c n A ω → Lift.reserve c n ((2-(ξ+ω))/2) ≤ C := by
  obtain ⟨M,p,G⟩ := paced_mass a b v (by linarith only [y,w]) w
  have k := sub_pos.mpr y
  have q : 0 < 1-Real.exp (-((2-(ξ+ω))/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos k)))
  refine ⟨M/(1-Real.exp (-((2-(ξ+ω))/2))),by positivity,?_⟩
  intro c n s d h z
  by_contra! t
  obtain ⟨x,_,I,u,V,W⟩ := annulus s d p k (by linarith only [v,w])
    (fun _ g ↦ Finset.mem_range.mp g) t
  rw [show 2-(2-(ξ+ω))=ξ+ω by ring] at W
  exact W.not_ge (G s h z (fun i r ↦ ⟨Finset.mem_range.mp (u r),V i r⟩))

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
