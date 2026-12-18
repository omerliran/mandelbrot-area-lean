module

public import MandelbrotArea.SurgeryBlocksFew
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
# Coverage with any fixed number of periods and bounded contacts per branch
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

public theorem Few.shield (h₀ : Few c H m δ q) (s : c ∉ attracting)
    (e : 0 < δ) (t : δ ≤ 1) (h : Stage c H m δ) (p : 0 < q) :
    Shield c H (m/q) (Younger.scale (4/δ+2)*growth q) := by
  rintro y ⟨i,l,u⟩
  have v : 0 < dist y c := by
    apply dist_pos.mpr
    rintro rfl
    exact LocalSize.no_zero s i ((critical_eq i y).trans u)
  by_contra! d
  rw [mul_assoc] at d
  exact h₀.excludes s e t h d (spread s p ⟨y,u,le_rfl⟩ v l)

public theorem forced (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (u : 0 < ℓ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Few c H m δ ℓ → Many c H m δ K q := by
  obtain ⟨K,k,d⟩ := crowd s w a
    (one_le_mul_of_one_le_of_one_le (Younger.scale_one (4/δ+2)) (growth_one ℓ)) u e t
  refine ⟨K,k,fun q ↦ ?_⟩
  filter_upwards [d q] with p f
  exact fun _ _ l y U₀ z ↦ f _ _ l y U₀ (z.shield s.2 e t U₀ u)

public theorem bounded (s : c ∈ exceptional) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (u : 0 < ℓ) (q : ℕ)
    (h : ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
      Low c A (p+m) ∧ Stage c H m δ ∧ Few c H m δ ℓ ∧
      ∀ i < m, ∀ g, Pull c ((1+δ)*dist c (Periods.central H).val) i g →
        Sites c ((1+δ)*dist c (Periods.central H).val) p q g) :
    Ample c := by
  by_contra w
  obtain ⟨K,_,d⟩ := forced s w a e t u
  obtain ⟨p,⟨H,m,r,y,g,z,b⟩,f⟩ := (h.and_eventually (d q)).exists
  obtain ⟨i,l,G,v,_,_,n,_⟩ := f H m r y g z
  rw [← r] at b
  exact n (b i l G v)

end Blocks

end
end MandelbrotArea.Periods.Surgery
