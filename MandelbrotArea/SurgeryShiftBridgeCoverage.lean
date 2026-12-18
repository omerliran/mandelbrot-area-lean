module

public import MandelbrotArea.SurgeryShiftBridgeSlope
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
# Coverage at complementary derivative records with separated contact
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

public theorem close (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ {a : ℂ} {R : ℝ} {i j : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → Flat c i j A →
      T * dist (follow W c) (critical (i+1) c) < ‖critical i c‖^2 := by
  obtain ⟨C,k,h⟩ := slope p b t A
  obtain ⟨U,l,g⟩ := Span.initial_comparison p b
  let K := 2*(U*dist 0 c + 1)*C
  have y : 0 < K := by unfold K; positivity
  filter_upwards [Span.free_unbounded s u p b y] with n z
  intro a R i j W w v
  by_contra! d
  have V := z w.pos w.prior w.room w.initial w.final w.scale w.branch w.contact
  have g' := (g s w.pos w.prior w.room w.initial w.final w.scale w.branch w.contact).2
  have X := g' 0 ⟨0,Nat.zero_le _,rfl⟩
  have Y : ‖W c‖ ≤ U*dist 0 c + 1 := by nlinarith only [X,sq_nonneg (‖W c‖-1)]
  exact V.not_ge ((h w d v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left Y (by norm_num)) (zero_le_one.trans k)))

public theorem coverage (s : c ∉ attracting)
    (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (A : ℝ)
    (h : ∃ᶠ n in atTop, ∃ (a : ℂ) (R : ℝ) (i j : ℕ) (W : ℂ → ℂ),
      ReturnAt c a R δ B i j n W ∧ Flat c i j A ∧ Moving c W i T) : Ample c := by
  by_contra u
  obtain ⟨_,⟨_,_,_,_,_,w,v,d⟩,x⟩ := (h.and_eventually (close s u p b t A)).exists
  exact (x w v).not_ge d

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
