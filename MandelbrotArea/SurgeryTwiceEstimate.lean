module

public import MandelbrotArea.SurgeryTwiceSeparation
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
# A uniform area test including records at twice the chosen period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Twice

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Windows Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem estimate (a : 0 < A) (p : 0 < δ) (q : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c H m}, Window c H m δ q →
      Low c A (period H+m) → dist c (central H).val * jac H ≤ M := by
  obtain ⟨L,l,u⟩ := separation δ q
  obtain ⟨D,d,k⟩ := Blocks.derivative a
    (one_le_mul_of_one_le_of_one_le (Younger.scale_one (4/δ+2)) (Blocks.growth_one (q+1)))
    l (by positivity : 0 < 2*(q+1))
  obtain ⟨M,e,f⟩ := equal_estimate q (show 0 < δ/4 by positivity) d
  exact ⟨M,e,fun h w ↦ f h.outside h.bunch (k h.outside h.shield w (u h))⟩

public theorem obstruction (s : c ∉ attracting) (w : ¬Ample c)
    (a : 0 < A) (p : 0 < δ) (q : ℕ) :
    ∀ᶠ n in atTop, ∀ (H : ↑components) (m : ℕ), period H = n →
      Low c A (n+m) → ¬Window c H m δ q := by
  obtain ⟨M,e,f⟩ := estimate a p q
  filter_upwards [Parabola.obstruction s e w] with n z
  rintro H m rfl k h
  have d := z H h.first
  exact d.not_ge ((f h k).trans (le_mul_of_one_le_right e.le (Crowd.times_one h.first.1)))

end Twice

end
end MandelbrotArea.Periods.Surgery
