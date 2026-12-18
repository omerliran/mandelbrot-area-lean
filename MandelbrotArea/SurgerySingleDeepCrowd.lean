module

public import MandelbrotArea.SurgerySingleDeepScaled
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
# A forced branch with arbitrarily many contacts in the central scales
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


@[expose] public def Many (c : ℂ) (H : ↑components) (m : ℕ) (δ K : ℝ) (q : ℕ) :=
  ∃ i < m, ∃ g, Pull c ((1+δ)*dist c (Periods.central H).val) i g ∧
    dist (g c) c ≤ K*dist (critical (period H) c) c ∧
    dist (critical (period H) c) c ≤ K*dist (g c) c ∧
    ¬Sites c ((1+δ)*dist c (Periods.central H).val) (period H) q g ∧
    ∀ x ∈ ball c ((1+δ)*dist c (Periods.central H).val), critical (period H) x = g x →
      ∃ G : ↑components, period G = period H+i+1 ∧ (Periods.central G).val = x

public theorem crowd (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (b : 1 ≤ B)
    (e : 0 < δ) (t : δ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Shield c H (m/2) B → Many c H m δ K q := by
  obtain ⟨K,k,d⟩ := band s w a e B
  refine ⟨K,k,fun q ↦ ?_⟩
  filter_upwards [d,obstruction s w e t a b k q] with p f v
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

public theorem thin (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (b : 1 ≤ B)
    (e : 0 < δ) (t : δ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Thin c H m B → Many c H m δ K q := by
  obtain ⟨K,k,d⟩ := crowd s w a (show 1 ≤ 10^126*B by linarith only [b]) e t
  refine ⟨K,k,fun q ↦ ?_⟩
  filter_upwards [d q] with p f
  exact fun _ _ l y U₀ z ↦ f _ _ l y U₀ (z.shield s.2 b)

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
