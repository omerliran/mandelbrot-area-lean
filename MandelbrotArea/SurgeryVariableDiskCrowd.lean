module

public import MandelbrotArea.SurgeryVariableDiskBand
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
# A necessary count at comparable radii and comparable derivatives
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

/-- The exponential intervals are in the actual radius and the actual derivative,
with independent losses in their two exponents. -/
public theorem crowd (s : c ∉ attracting) (f : ¬Ample c)
    (a : 1 ≤ A) (b : 0 < B) (t : 0 < T) (e : 0 < α) (u : α ≤ 2)
    (v : 0 < η) (z : η ≤ 1) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ᶠ n in atTop, Low c A (n+1) →
      Contacts.Deep c n L → ∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c‖) →
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ ∃ I : Finset ℕ,
        (∀ i ∈ I, i < n ∧ T*r < ‖critical i c‖ ∧
          Real.exp x * ‖critical n c‖ ≤ ‖critical i c‖ ∧
          ‖critical i c‖ < Real.exp (x+1) * ‖critical n c‖ ∧
          1/(512*A)*Real.exp y ≤ ‖dyn c (i+1)‖ ∧
          ‖dyn c (i+1)‖ < 1/(512*A)*Real.exp (y+1)) ∧
        B*Real.exp ((2-α)*x+(1-η)*y) < I.card := by
  let μ := 1/(512*A)
  have p : 0 < μ := by unfold μ; positivity
  have q : 0 < 1-Real.exp (-η) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos v))
  obtain ⟨L,l,H⟩ := far s f a (show 0 < B/(μ*(1-Real.exp (-η))) by positivity) t e u
  refine ⟨L,l,?_⟩
  filter_upwards [H] with n h
  intro w d r o g
  obtain ⟨x,X,J,k,m⟩ := h w d r o g
  have V (i) (b : i ∈ J) : μ ≤ ‖dyn c (i+1)‖ :=
    low_floor s a w (Powers.weaker d (by linarith only [l])) _
      (Nat.succ_le_succ (k i b).1.le)
  rw [div_mul_eq_mul_div] at m
  obtain ⟨y,Y,I,U,F,j⟩ := band p (by positivity) v z V m
  refine ⟨x,y,X,Y,I,?_,?_⟩
  · intro i b
    obtain ⟨a,t,m,w⟩ := k i (U b)
    refine ⟨a,t,?_,?_,F i b⟩
    · have M := Real.exp_le_exp.mpr m
      rw [Prefix.stretch,Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i))
        (norm_pos_iff.mpr (LocalSize.no_zero s n))),
        le_div_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s n))] at M
      exact M
    have W := Real.exp_lt_exp.mpr w
    rw [Prefix.stretch,Real.exp_log (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i))
      (norm_pos_iff.mpr (LocalSize.no_zero s n))),
      div_lt_iff₀ (norm_pos_iff.mpr (LocalSize.no_zero s n))] at W
    exact W
  rw [Real.exp_add,← mul_assoc]
  exact j

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
