module

public import MandelbrotArea.SurgeryShiftBridgeCore
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Normalizing a contact by the nearest precritical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

public theorem inside (p : 0 < δ) (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ}
      (u : ReturnAt c a R δ B i j n W), Room (u.meeting p) K := by
  obtain ⟨T,t,e⟩ := Span.initial_comparison p b
  let H := 1 + 2/δ
  have k : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  let K := Punctures.cost (2*H) T*Span.thickness H
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro c a R i j n W h
  have v := h.core p
  have z : c ∈ closedBall c (dist a c + δ/2*dist a c) :=
    mem_closedBall_self (by positivity)
  obtain ⟨Y,f⟩ := Span.nearest h.pos h.prior
  obtain ⟨l,d,g⟩ := f.root
  have P : dist (follow W c) c ≤ T * dist (Y c) c := by
    rw [follow_dist]
    exact (e h.outside h.pos h.prior h.room h.initial h.final h.scale h.branch h.contact).2 _ f.member
  refine ⟨v,?_⟩
  intro x u
  change x ∈ ball c (dist a c + δ/2*dist a c) at u
  have M := Span.compare_roots h.prior v h.final d h.branch.forward g z (ball_subset_closedBall u) t P
  have U := f.uniform h.outside (mul_pos (half_pos p) h.positive)
    h.margin k (ReturnAt.width p c a) u h.initial
  change dist x (follow W x) ≤ _ * dist x (critical (i+1) x)
  rw [dist_comm x,dist_comm x,Gap.square_distance]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ K) (sq_nonneg _))
  exact M.trans ((mul_le_mul_of_nonneg_left U (zero_le_one.trans (cost_one t _))).trans_eq
    (by unfold K H;ring))

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
