module

public import MandelbrotArea.SurgeryVariableDiskWindow
public import MandelbrotArea.QuadTrackCoverage
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Extracting a single logarithmic interval from a large weighted sum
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

/-- Discrete selection without a prescribed lattice for the logarithms. -/
public theorem slice (z : 0 < η) (p : 0 < B) (X w : ℕ → ℝ)
    (a : ∀ i ∈ I, 0 ≤ X i ∧ 0 ≤ w i)
    (m : B/(1-Real.exp (-η)) < ∑ i ∈ I, Real.exp (-η*X i)*w i) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ J : Finset ℕ, J ⊆ I ∧
      (∀ i ∈ J, t ≤ X i ∧ X i < t+1) ∧ B < ∑ i ∈ J, w i := by
  have y := Real.exp_pos (-η)
  have q : 0 < 1-Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos z))
  induction I using Finset.strongInductionOn generalizing X with
  | _ I ih =>
    have d : I.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      rintro rfl
      rw [Finset.sum_empty] at m
      exact (by positivity : 0 < B/(1-Real.exp (-η))).not_ge m.le
    obtain ⟨k,g,H⟩ := I.exists_min_image X d
    let f := fun i ↦ X i < X k+1
    let J := I.filter f
    let V := I.filter (fun i ↦ ¬f i)
    by_cases b : B < ∑ i ∈ J, w i
    · exact ⟨X k,(a k g).1,J,Finset.filter_subset _ _,fun i l ↦
        ⟨H i (Finset.mem_filter.mp l).1,(Finset.mem_filter.mp l).2⟩,b⟩
    have u : V ⊂ I := by
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro l
      exact (Finset.mem_filter.mp (l g)).2 (by unfold f; linarith)
    have Z : (∑ i ∈ J, Real.exp (-η*X i)*w i) ≤ B := by
      apply le_trans _ (not_lt.mp b)
      apply Finset.sum_le_sum
      intro i l
      obtain ⟨r,s⟩ := a i (Finset.mem_filter.mp l).1
      exact mul_le_of_le_one_left s
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [z]) r))
    have W : ∀ i ∈ V, 0 ≤ X i-1 ∧ 0 ≤ w i := by
      intro i l
      have R : X k+1 ≤ X i := le_of_not_gt (Finset.mem_filter.mp l).2
      exact ⟨by linarith only [(a k g).1,R],(a i (u.1 l)).2⟩
    have E : B/(1-Real.exp (-η)) < ∑ i ∈ V, Real.exp (-η*(X i-1))*w i := by
      rw [← Finset.sum_filter_add_sum_filter_not I f] at m
      apply lt_of_mul_lt_mul_left _ y.le
      rw [Finset.mul_sum]
      have A (i : ℕ) : Real.exp (-η)*(Real.exp (-η*(X i-1))*w i) =
          Real.exp (-η*X i)*w i := by
        rw [← mul_assoc,← Real.exp_add,show -η + -η*(X i-1) = -η*X i by ring]
      simp only [A]
      have Q := div_mul_cancel₀ B q.ne'
      change B/(1-Real.exp (-η)) < (∑ i ∈ J, Real.exp (-η*X i)*w i) +
        (∑ i ∈ V, Real.exp (-η*X i)*w i) at m
      linarith only [Q,m,Z]
    obtain ⟨t,r,K,b,K₀,N⟩ := ih V u (fun i ↦ X i-1) W E
    refine ⟨t+1,by positivity,K,b.trans u.1,?_,N⟩
    intro i l
    obtain ⟨h,j⟩ := K₀ i l
    constructor <;> linarith only [h,j]

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
