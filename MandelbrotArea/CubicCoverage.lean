module

public import MandelbrotArea.CubicComparison
public import MandelbrotArea.UniformReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage from logarithmically isolated centers

Every failure of coverage requires competition from another center
at each sufficiently late bounded-derivative time, even if the orbit
returns arbitrarily close to zero.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction.Carve

public theorem spaced_coverage (s : c ∉ attracting) (k : 0 < C)
    (h : ∃ᶠ n : ℕ in atTop, ‖dyn c n‖ ≤ C ∧
      ∃ H : ↑components, period H = n ∧ spaced c H) : Ample c := by
  obtain ⟨b,m,g⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose V u r using fun i ↦ (g i).2
  have j : Injective V := by
    intro i k e
    exact m.injective ((u i).symm.trans ((congrArg period e).trans (u k)))
  apply ample_of_scores V j (show 0 < (Real.exp 1 * C)^2 by positivity)
  intro i
  have a := (r i).score s
  rw [u i] at a
  exact (a.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (g i).1 (Real.exp_pos 1).le) 2)).trans (le_mul_of_one_le_right (by positivity) (by simp))

@[expose] public def rival (c : ℂ) (H : ↑components) :=
  ∃ G : ↑components, G ≠ H ∧ period G ≤ period H ∧
    dist c (central G).val < 16 * ((period H/period G:ℕ):ℝ)^2 *
      (factor (sizeFactor c (period H)) * dist c (central H).val)

public lemma rival_iff (H : ↑components) : rival c H ↔ ¬spaced c H := by
  simp [spaced,rival,Alone]

public theorem eventual_rivals (s : c ∉ attracting) (v : ¬Ample c) (k : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ‖dyn c n‖ ≤ C → ∀ H : ↑components, period H = n → rival c H := by
  by_contra! h
  apply v (spaced_coverage s k (h.mono ?_))
  rintro n ⟨a,H,d,e⟩
  exact ⟨a,H,d,not_not.mp (mt (rival_iff H).mpr e)⟩

public theorem frequent_rivals :
    ∃ K : ℝ, 0 < K ∧ ∀ c, InfiniteReturns c → ¬Ample c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ‖dyn c (i+1)‖ < K ∧
        ∀ H : ↑components, period H = i+1 → rival c H := by
  obtain ⟨K,k,t⟩ := uniform_return
  refine ⟨K,k,?_⟩
  intro c u a δ p
  obtain ⟨N,v⟩ := eventually_atTop.mp (eventual_rivals u.exceptional_mem.2 a k)
  refine ((t c u δ p).and_eventually (eventually_ge_atTop N)).mono ?_
  rintro n ⟨⟨l,b⟩,h⟩
  exact ⟨l,b,v _ (by omega) b.le⟩

end
end MandelbrotArea.Periods.Renorm.Visits
