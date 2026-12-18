module

public import MandelbrotArea.SurgeryBlocksBand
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
# Fixed fractional clearance forces a moving branch carrying many centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem crowd (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (b : 1 ≤ B) (o : 0 < ℓ)
    (e : 0 < δ) (t : δ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Shield c H (m/ℓ) B → Many c H m δ K q := by
  obtain ⟨K,k,d⟩ := band s w a e o B
  refine ⟨K,k,fun q ↦ ?_⟩
  filter_upwards [d,obstruction s w e t a b k o q] with p f v
  rintro H m rfl u U₀ y
  have h := f H m rfl u U₀ y
  unfold EmptyBand at h
  push Not at h
  obtain ⟨z,⟨i,l,j⟩,h,g⟩ := h
  have x := center_dist_pos s.2 H
  obtain ⟨G,r,o⟩ := moving U₀.initial (by have := U₀.short;omega) j (by positivity)
  subst z
  exact ⟨i,l,G,r,g,h,fun T ↦ v H m rfl u U₀ y ⟨i,l,G,r,g,h,T⟩,
    fun _ m z ↦ exact_period U₀.short U₀.initial l r m z⟩

end Blocks

end
end MandelbrotArea.Periods.Surgery
