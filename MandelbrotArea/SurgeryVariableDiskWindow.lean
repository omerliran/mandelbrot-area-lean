module

public import MandelbrotArea.SurgeryVariableDiskMass
public import MandelbrotArea.RescaleMotionFloor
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
# A mass bound through all earlier visits at any fixed multiple of the clearance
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

/-- Before the first visit below r, all visits within a fixed factor of r have
bounded total inverse derivative provided a derivative floor is available. -/
public theorem clear_mass (u : 0 < μ) (t : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → (∀ i ≤ n, μ ≤ ‖dyn c i‖) →
      (∀ i < n, r ≤ ‖critical i c‖) →
      (∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ T*r) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ C := by
  let S := max 1 (1024*T^2/μ)
  obtain ⟨C,p,F⟩ := mass (show 1 ≤ S from le_max_left _ _)
  refine ⟨C,p,?_⟩
  intro c n r I s e h g v
  let d := r^2*μ/1024
  have o : 0 < d := by unfold d; positivity
  have w : Wide c n d := Cascade.wide o u (d:=r^2)
    (by unfold d; linarith only [mul_pos (sq_pos_of_pos e) u]) h
    (fun i m ↦ pow_le_pow_left₀ e.le (g i m) 2)
  rw [← Finset.sum_image (g:=fun i : ℕ ↦ i+1) (f:=fun j ↦ ‖dyn c j‖⁻¹)
    (by intro i _ j _ a; exact Nat.succ.inj a)]
  apply F s o w
  intro j y
  obtain ⟨i,k,rfl⟩ := Finset.mem_image.mp y
  refine ⟨(v i k).1,?_⟩
  rw [square_distance]
  apply (pow_le_pow_left₀ (norm_nonneg _) (v i k).2 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 1024*T^2/μ ≤ S from le_max_right _ _) o.le)
  unfold d
  exact le_of_eq (by field_simp)

public lemma low_floor (s : c ∉ attracting) (a : 1 ≤ A)
    (h : Low c A (n+1)) (d : Contacts.Deep c n 1000) :
    ∀ i ≤ n+1, 1/(512*A) ≤ ‖dyn c i‖ := by
  have y := Span.Motion.floor s d
  rw [Powers.model,norm_mul] at y
  intro i e
  have x := h i e
  rw [critical_step] at x
  rw [div_le_iff₀ (by positivity)]
  linarith only [x,y]

public theorem low_mass (a : 1 ≤ A) (t : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → Low c A (n+1) → Contacts.Deep c n 1000 →
      (∀ i < n, r ≤ ‖critical i c‖) →
      (∀ i ∈ I, i < n ∧ ‖critical i c‖ ≤ T*r) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ C := by
  obtain ⟨C,p,F⟩ := clear_mass (show 0 < 1/(512*A) by positivity) t
  refine ⟨C,p,?_⟩
  intro c n r I s e h d g v
  exact F s e (fun i l ↦ low_floor s a h d i (l.trans (Nat.le_succ n))) g v

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
