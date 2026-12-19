module

public import MandelbrotArea.SurgeryTerminalPackingShieldedMass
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
# Power decay for the energy beyond a relative cutoff at a shielded return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TerminalPacking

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
open VariableDisk
open Gap.ContactsAtScale

public lemma radial_mass (b : 1 ≤ B) (p : 0 < δ) (a : 1 ≤ A) (w : 0 ≤ ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k : ℕ} {I : Finset ℕ} {t : ℝ},
      InfiniteReturns c → Shielded c k B → δ ≤ ‖dyn c (k+1)‖ → 0 ≤ t →
      (∀ i ∈ I, i ≤ k ∧ stretch c k i ≤ t ∧ ‖dyn c (i+1)‖⁻¹ ≤ A*Real.exp (ω*t)) →
      (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ C*Real.exp ((4+3*ω)*t) := by
  obtain ⟨D,d,H⟩ := shielded_mass b p
  refine ⟨D*A^3,by positivity,?_⟩
  intro c k I t s h e g u
  have x := Real.one_le_exp_iff.mpr g
  have z := one_le_mul_of_one_le_of_one_le a (Real.one_le_exp_iff.mpr (mul_nonneg w g))
  have Y (i) (v : i ∈ I) : i ≤ k ∧ ‖critical i c‖ ≤ Real.exp t*‖critical k c‖ ∧
      ‖dyn c (i+1)‖⁻¹ ≤ A*Real.exp (ω*t) := by
    obtain ⟨l,m,r⟩ := u i v
    refine ⟨l,?_,r⟩
    rw [← div_le_iff₀ (norm_pos_iff.mpr (s.no_center k)),← Timing.radial s.exceptional_mem.2]
    exact Real.exp_le_exp.mpr m
  apply (H s h e x z Y).trans_eq
  rw [show (4+3*ω)*t = (4:ℕ)*t+(3:ℕ)*(ω*t) by push_cast;ring,
    Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  ring

/-- A bound on a cumulative positive measure implies a power tail.
The offset can be negative, but the mass estimate must then hold
throughout the enlarged interval. -/
public theorem tail (X V : ℕ → ℝ) (p : 0 < C) (a : 0 ≤ A) (b : A < D)
    (l : ∀ i ∈ I, t ≤ X i ∧ 0 ≤ V i)
    (h : ∀ u : ℝ, t ≤ u → ∀ J : Finset ℕ, J ⊆ I → (∀ i ∈ J, X i ≤ u) →
      (∑ i ∈ J, V i) ≤ C*Real.exp (A*u)) :
    (∑ i ∈ I, Real.exp (-D*X i)*V i) ≤
      (C*Real.exp A*Real.exp (-(D-A)*t))/(1-Real.exp (-(D-A))) := by
  let w := fun i ↦ Real.exp (-A*X i)*V i
  let f := fun i ↦ X i-t
  have g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr b)))
  rw [mul_div_right_comm]
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((D-A)*t))
  rw [mul_left_comm,neg_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one,Finset.mul_sum]
  have E : (∑ i ∈ I, Real.exp ((D-A)*t)*(Real.exp (-D*X i)*V i)) =
      ∑ i ∈ I, Real.exp (-(D-A)*f i)*w i := by
    apply Finset.sum_congr rfl
    intro i _
    unfold f w
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  rw [E]
  by_contra! y
  obtain ⟨x,o,J,u,v,m⟩ := VariableDisk.slice (sub_pos.mpr b)
    (by positivity) f w (fun i r ↦ ⟨sub_nonneg.mpr (l i r).1,
      mul_nonneg (Real.exp_pos _).le (l i r).2⟩) y
  have W := h (x+t+1) (by linarith only [o]) J u (fun i j ↦ by
    have := (v i j).2
    unfold f at this
    linarith only [this])
  apply m.not_ge
  have H := mul_le_mul_of_nonneg_left W (Real.exp_pos (-A*(x+t))).le
  rw [Finset.mul_sum,mul_left_comm,← Real.exp_add,show -A*(x+t)+A*(x+t+1) = A by ring] at H
  apply le_trans _ H
  apply Finset.sum_le_sum
  intro i r
  have e := (v _ r).1
  unfold f at e
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith only [e]) (neg_nonpos.mpr a))) (l i (u r)).2

end TerminalPacking

end
end MandelbrotArea.Periods.Surgery
