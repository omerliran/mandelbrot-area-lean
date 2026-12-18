module

public import MandelbrotArea.SurgeryMovingProductSize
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
# An obstruction involving only complementary products of the relevant lengths
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace MovingProduct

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

public theorem either_large (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∀ᶠ m in atTop, δ ≤ Contacts.gain c m → ∀ i j, i+1+j = m →
      PrefixPacking.Protected c i j B →
      A < ‖critical i c‖*weight c i j ∨
      ∃ k l, k+l < j ∧ A * (‖critical l c‖^2 * ‖dyn c k‖) < ‖critical i c‖^2 * weight c i j := by
  obtain ⟨C,k,h⟩ := multiplier p b t
  obtain ⟨N,F⟩ := eventually_atTop.mp (Span.free_unbounded s u p b (mul_pos k t))
  filter_upwards [eventually_ge_atTop (2*N+1)] with m l
  rintro v i j rfl y
  obtain ⟨a,R,W,z⟩ := PrefixPacking.reach s p v y
  have H := F (max i j) (by omega) z.pos z.prior z.room z.initial z.final z.scale z.branch z.contact
  by_cases f : Budget c i j (‖critical i c‖^2) A
  · exact Or.inl (lt_of_mul_lt_mul_left (H.trans_le (h z f)) k.le)
  unfold Budget at f
  push Not at f
  exact Or.inr f

public theorem obstruction (s : c ∉ attracting) (u : ¬Ample c)
    (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A) :
    ∀ᶠ m in atTop, δ ≤ Contacts.gain c m → ∀ i j, i+1+j = m →
      PrefixPacking.Protected c i j B →
      A*‖dyn c i‖ < ‖dyn c m‖ ∨
      ∃ k l, k+l < j ∧ A * ‖dyn c i‖ * ‖critical l c‖^2 * ‖dyn c k‖ <
        ‖critical i c‖ * ‖dyn c m‖ := by
  filter_upwards [either_large s u p b (half_pos t)] with m y
  rintro v i j rfl h
  have l := norm_pos_iff.mpr (no_short_of_out s i).nonzero
  have w := weight_eq c i j
  rw [critical_step] at w
  rcases y v i j rfl h with a|⟨k,q,f,g⟩
  · exact Or.inl (by linarith only [w,mul_lt_mul_of_pos_right a l])
  exact Or.inr ⟨k,q,f,by linarith only [congrArg (· * ‖critical i c‖) w,
    mul_lt_mul_of_pos_right g l]⟩

public theorem coverage (s : c ∉ attracting)
    (p : 0 < δ) (b : 1 ≤ B) (t : 0 < A)
    (h : ∃ᶠ m in atTop, δ ≤ Contacts.gain c m ∧ ∃ i j, i+1+j = m ∧ PrefixPacking.Protected c i j B ∧
      ‖dyn c m‖ ≤ A*‖dyn c i‖ ∧ ∀ k l, k+l < j →
      ‖critical i c‖ * ‖dyn c m‖ ≤ A * ‖dyn c i‖ * ‖critical l c‖^2 * ‖dyn c k‖) :
    Ample c := by
  by_contra f
  obtain ⟨m,⟨v,i,j,e,g,k,d⟩,z⟩ := (h.and_eventually (obstruction s f p b t)).exists
  rcases z v i j e g with x|⟨a,r,l,w⟩
  · exact x.not_ge k
  exact w.not_ge (d a r l)

end MovingProduct

end
end MandelbrotArea.Periods.Surgery
