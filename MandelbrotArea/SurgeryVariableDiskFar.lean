module

public import MandelbrotArea.SurgeryVariableDiskAnnulus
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
# Far annuli forced at every sufficiently deep derivative record without coverage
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

public lemma large (s : c ∉ attracting) (f : ¬Ample c)
    (a : 1 ≤ A) (b : 0 < B) (e : 0 < α) (u : α ≤ 2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ᶠ n in atTop, Low c A (n+1) →
      Contacts.Deep c n L → B < Lift.reserve c n (α/2) := by
  by_contra h
  apply f
  apply Lift.coverage s a b (show 0 < α/8 by positivity) (by linarith only [u])
  intro L l
  have H := not_eventually.mp (fun v ↦ h ⟨L,l,v⟩)
  rw [show 4*(α/8) = α/2 by ring]
  apply H.mono
  intro n x
  obtain ⟨p,q⟩ := not_imp.mp x
  obtain ⟨d,m⟩ := not_imp.mp q
  exact ⟨p.bounded,d,le_of_not_gt m⟩

/-- The previous minimum r can be taken exactly, but any positive lower bound
on the earlier radii suffices. No upper cutoff on the earlier derivatives is used. -/
public theorem far (s : c ∉ attracting) (f : ¬Ample c)
    (a : 1 ≤ A) (b : 0 < B) (t : 0 < T) (e : 0 < α) (u : α ≤ 2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ᶠ n in atTop, Low c A (n+1) →
      Contacts.Deep c n L → ∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c‖) →
      ∃ t : ℝ, 0 ≤ t ∧ ∃ J : Finset ℕ,
        (∀ i ∈ J, i < n ∧ T*r < ‖critical i c‖ ∧
          t ≤ stretch c n i ∧ stretch c n i < t+1) ∧
        B*Real.exp ((2-α)*t) < ∑ i ∈ J, ‖dyn c (i+1)‖⁻¹ := by
  obtain ⟨C,p,G⟩ := low_mass a t
  have y : 0 < 1-Real.exp (-(α/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos e)))
  obtain ⟨L,l,H⟩ := large s f a
    (show 0 < C+B/(1-Real.exp (-(α/2))) by positivity) e u
  refine ⟨L,l,?_⟩
  filter_upwards [H] with n h
  intro v d r o g
  let P := fun i ↦ ‖critical i c‖ ≤ T*r
  let J := (Finset.range n).filter P
  let I := (Finset.range n).filter (fun i ↦ ¬ P i)
  have D : Contacts.Deep c n 1 := Powers.weaker d (by linarith only [l])
  have W : (∑ i ∈ J, Real.exp (α/2*stretch c n i)*Weight.term c n i) ≤ C := by
    refine le_trans (Finset.sum_le_sum (fun i m ↦ term_le s D
      (Finset.mem_range.mp (Finset.mem_filter.mp m).1) (by linarith only [u])))
      (G s o v (Powers.weaker d (by linarith only [l])) g ?_)
    intro i k
    obtain ⟨x,z⟩ := Finset.mem_filter.mp k
    exact ⟨Finset.mem_range.mp x,z⟩
  have Z : B/(1-Real.exp (-(α/2))) <
      ∑ i ∈ I, Real.exp (α/2*stretch c n i)*Weight.term c n i := by
    have K := h v d
    rw [Lift.reserve,← Finset.sum_filter_add_sum_filter_not (Finset.range n) P] at K
    exact lt_of_not_ge fun E ↦ K.not_ge (add_le_add W E)
  obtain ⟨w,p,F,k,x,m⟩ := annulus s D b e u
    (fun i r ↦ Finset.mem_range.mp (Finset.mem_filter.mp r).1) Z
  refine ⟨w,p,F,?_,m⟩
  intro i r
  obtain ⟨z,y⟩ := Finset.mem_filter.mp (k r)
  exact ⟨Finset.mem_range.mp z,lt_of_not_ge y,x i r⟩

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
