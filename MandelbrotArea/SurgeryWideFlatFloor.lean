module

public import MandelbrotArea.SurgeryWideFlatExclude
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
# Root clearance gives an injective disk through every nearby critical image
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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

@[expose] public def Shield (c : ℂ) (q : ℕ) (r B : ℝ) :=
  ∀ z ∈ zeros c q, r^2 ≤ B*dist z c

public lemma Shield.lower (h : Shield c q r B) (s : c ∉ attracting)
    (b : 1 ≤ B) (l : i ≤ q) : r ≤ B*Span.scaleCost*‖critical i c‖ := by
  obtain ⟨x,⟨j,t,w⟩,e⟩ := Span.first_root s i
  have u := one_le_mul_of_one_le_of_one_le b Span.scale_one
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans u) (norm_nonneg _))
  refine (h x ⟨j,t.trans l,w⟩).trans ?_
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left e (zero_le_one.trans b)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ u (by decide : 2 ≠ 0)) (sq_nonneg _)

public lemma Shield.free (h : Shield c q r B) (b : 1 ≤ B) (l : i ≤ q)
    (a : B*R ≤ r^2) (v : x ∈ ball c R) : (quad c)^[i] x ≠ 0 := by
  intro g
  exact (mul_lt_mul_of_pos_left (mem_ball.mp v) (one_pos.trans_le b)).not_ge
    (a.trans (h x ⟨i,l,g⟩))

public lemma next_injective (h : ClearDisk c i R) (a : r ≤ R/16) :
    InjOn ((quad c)^[i+1]) (ball c r) := by
  have p := norm_pos_iff.mpr (show critical i c ≠ 0 by
    rw [critical_eq]
    exact h.avoids _ le_rfl _ (mem_ball_self h.pos))
  have d : MapsTo ((quad c)^[i]) (ball c r) (ball (critical i c) ‖critical i c‖) :=
    fun _ u ↦ mem_ball.mpr ((h.orbit le_rfl
      (mem_closedBall.mpr ((mem_ball.mp u).le.trans a))).trans_lt (half_lt_self p))
  rw [iterate_succ']
  exact (HalfProduct.square c _).comp (h.inj.mono
    (ball_subset_ball (by linarith only [a,h.pos]))) d

public theorem nearby_core (b : 1 ≤ B) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ {c : ℂ} {q k : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → Shield c q r B → k ≤ q →
      dist (critical k c) c ≤ 2*r^2 → Extension.Base c k (σ*r) := by
  obtain ⟨a,p,o,F⟩ := Extension.base (show 1 ≤ 2*B by linarith only [b])
  let σ := a/(4*(B*Span.scaleCost))
  have b' := one_pos.trans_le b
  have y := one_le_mul_of_one_le_of_one_le b Span.scale_one
  have C := one_pos.trans_le Span.scale_one
  have u := one_pos.trans_le y
  have d : 0 < σ := by unfold σ; positivity
  have e : σ*(B*Span.scaleCost) = a/4 := by unfold σ; field_simp
  have t : σ ≤ 1 := by linarith only [e,le_mul_of_one_le_right d.le y,o]
  refine ⟨σ,d,t,?_⟩
  intro c q k r s r₀ h l f
  have z (i) (v : i ≤ k) : σ*r ≤ a*‖critical i c‖/4 := by
    linarith only [mul_le_mul_of_nonneg_left (h.lower s b (v.trans l)) d.le,
      congrArg (· * ‖critical i c‖) e]
  refine ⟨mul_pos d r₀,fun i v ↦ ?_,by positivity,?_,?_⟩
  · linarith only [z i v,mul_le_of_le_one_left (norm_nonneg (critical i c)) o,
      norm_nonneg (critical i c)]
  · rcases k with _|i
    · exact injOn_id _
    rw [square_distance] at f
    have k₀ : Shielded c i (2*B) := fun j g x w ↦ by
      linarith only [f,h x ⟨j,g.trans (Nat.le_of_succ_le l),w⟩]
    apply next_injective (F s k₀).clear
    linarith only [pow_le_pow_left₀ (mul_pos d r₀).le (z i (Nat.le_succ i)) 2]
  intro i v x m
  apply h.free b (v.trans l) _ m
  have j := le_mul_of_one_le_right (mul_pos d b').le Span.scale_one
  have w : B*σ^2 ≤ 1 := by
    linarith only [e,j,o,mul_le_mul_of_nonneg_left
      (show σ^2 ≤ σ by nlinarith only [d,t]) b'.le]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg r),sq_nonneg r]

end WideFlat

end
end MandelbrotArea.Periods.Surgery
