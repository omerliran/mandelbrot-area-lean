module

public import MandelbrotArea.SurgeryVariableDiskEarlier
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
# Earlier returns with much smaller time times a subquadratic power of the radius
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

/-- A deep low derivative return must admit a strictly earlier first hit
with an arbitrarily better value of (i+1)|P_i|^(2-α), if coverage fails. -/
public theorem descent (s : c ∉ attracting) (f : ¬Ample c)
    (a : 1 ≤ A) (b : 0 < B) (t : 0 < T) (e : 0 < α) (v : α ≤ 2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ᶠ n in atTop, Low c A (n+1) →
      Contacts.Deep c n L → ∀ r : ℝ, 0 < r → (∀ i < n, r ≤ ‖critical i c‖) →
      ∃ i < n, (∀ j < i, T*r < ‖critical j c‖ ∧ ‖critical i c‖ < ‖critical j c‖) ∧
        B*((i:ℝ)+1)*Real.exp ((2-α)*stretch c n i) < n := by
  let μ := 1/(512*A)
  have u : 0 < μ := by unfold μ; positivity
  obtain ⟨C,p,F⟩ := blocks
  obtain ⟨L,l,H⟩ := crowd s f a (show 0 < B*Real.exp 4*C by positivity) t e v
    (show (0:ℝ)<1 from one_pos) le_rfl
  refine ⟨L,l,?_⟩
  filter_upwards [H] with n h
  intro w d r o g
  obtain ⟨x,y,_,_,I,k,m⟩ := h w d r o g
  rw [sub_self,zero_mul,add_zero] at m
  refine earlier s b p v e.le (fun i z ↦ ⟨(k i z).1,(k i z).2.1,(k i z).2.2.1,
    (k i z).2.2.2.1⟩) m ?_
  intro j z y₀
  have r₀ := norm_pos_iff.mpr (LocalSize.no_zero s n)
  refine F (by positivity) (show 0 < μ*Real.exp y by positivity) z y₀ ?_
  intro i b
  obtain ⟨m,_,K,P,U,V⟩ := k i b
  refine ⟨m,K,?_,U,?_⟩
  · rw [Real.exp_add,mul_comm (Real.exp x),mul_assoc] at P
    exact P.le.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity))
  rw [Real.exp_add,← mul_assoc] at V
  apply V.le.trans
  rw [mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (show Real.exp 1 ≤ 16 by linarith only [Real.exp_one_lt_three]) (by positivity)

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
