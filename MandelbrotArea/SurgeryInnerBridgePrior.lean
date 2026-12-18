module

public import MandelbrotArea.SurgeryInnerBridgePath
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
# Controlling the dynamic displacement by all earlier critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

public theorem prior (p : 0 < δ) (b : 1 ≤ B) :
    ∃ ι : ℝ, 0 < ι ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → ∀ l < j,
        ι * dist (follow W c) (critical (i+1) c) ≤ ‖critical l c‖^2 := by
  obtain ⟨K,k,h⟩ := ShiftBridge.inside p b
  have t := one_pos.trans_le Span.scale_one
  have v : 0 < (K+1)*B*Span.scaleCost := by positivity
  refine ⟨1/((K+1)*B*Span.scaleCost),one_div_pos.mpr v,?_⟩
  intro c a R i j n W u l y
  obtain ⟨z,⟨r,q,g⟩,w⟩ := Span.first_root u.outside l
  have e : Earlier c (n+1) z := ⟨r,by have := u.final;omega,g⟩
  rw [one_div,inv_mul_le_iff₀ v,mul_assoc ((K+1)*B)]
  exact (u.clearance p (h u) k e).trans (mul_le_mul_of_nonneg_left w (by positivity))

public lemma apart (u : ReturnAt c a R δ B i j n W) :
    follow W c ≠ critical (i+1) c := by
  intro h
  apply LocalSize.no_zero u.outside (i+1+j)
  rw [← critical_split,← h]
  exact u.branch.forward.ends _ (mem_ball_self u.pos)

public lemma minimum (s : c ∉ attracting) (a : 1 ≤ A) (f : Flat c i j A) :
    ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧ (∀ l ≤ j, M ≤ ‖dyn c l‖) ∧
      M ≤ ‖deriv ((quad c)^[j]) (critical (i+1) c)‖ ∧
      ‖deriv ((quad c)^[j]) (critical (i+1) c)‖ ≤ A*M := by
  have p := one_pos.trans_le a
  have d := (no_short_of_out s (j+(i+1))).nonzero
  rw [dyn_add] at d
  have h := norm_pos_iff.mpr (left_ne_zero_of_mul d)
  have k l (q : l ≤ j) := (div_le_iff₀' p).mpr (f l q)
  refine ⟨_,div_pos h p,?_,k,div_le_self h.le a,le_of_eq (mul_div_cancel₀ _ p.ne').symm⟩
  simpa only [show dyn c 0 = 1 from rfl,norm_one] using k 0 (Nat.zero_le _)

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
