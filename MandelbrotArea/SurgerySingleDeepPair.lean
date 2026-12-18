module

public import MandelbrotArea.SurgerySingleDeepCrowd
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
# At most two periods force contacts on a single moving branch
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


@[expose] public def Pair (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) :=
  ∃ n : ℕ, ∀ G : ↑components, period H < period G → period G ≤ period H+m →
    dist c (Periods.central G).val < (1+δ)*dist c (Periods.central H).val →
      period G = n

public theorem force (s : c ∉ attracting) (e : 0 < δ) (t : δ ≤ 1)
    (U₀ : Stage c H m δ) (l : i < m) (j : (quad c)^[i] z = 0)
    (b : Younger.scale (4/δ+2)*dist z c < dist (critical (period H) c) c) :
    ∃ G : ↑components, period G = period H+i+1 ∧
      dist c (Periods.central G).val < (1+δ)*dist c (Periods.central H).val := by
  have h := center_dist_pos s H
  obtain ⟨g,G,o⟩ := moving U₀.initial (by have := U₀.short;omega) j (by positivity)
  by_contra! w
  have k (x) (m : x ∈ ball c ((1+δ)*dist c (Periods.central H).val)) :
      critical (period H) x ≠ g x := by
    intro y
    obtain ⟨F,f,rfl⟩ := exact_period U₀.short U₀.initial l G m y
    exact (w F f).not_gt (by rwa [← mem_ball,mem_ball,dist_comm])
  have d := U₀.omitted s e t l G k c (mem_closedBall_self (by positivity))
  rw [o] at d
  exact b.not_ge d

public theorem Pair.thin (h : Pair c H m δ) (s : c ∉ attracting) (e : 0 < δ) (t : δ ≤ 1)
    (U₀ : Stage c H m δ) : Thin c H m (Younger.scale (4/δ+2)) := by
  obtain ⟨n,k⟩ := h
  intro i a j b y z f g r q
  obtain ⟨G,l,u⟩ := force s e t U₀ a f r
  obtain ⟨F,p,v⟩ := force s e t U₀ b g q
  have x := k G (by omega) (by omega) u
  have w := k F (by omega) (by omega) v
  omega

public theorem pair (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℕ, ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → Stage c H m δ → Pair c H m δ → Many c H m δ K q := by
  obtain ⟨K,k,d⟩ := thin s w a (Younger.scale_one (4/δ+2)) e t
  refine ⟨K,k,fun q ↦ ?_⟩
  filter_upwards [d q] with p f
  exact fun _ _ l y U₀ z ↦ f _ _ l y U₀ (z.thin s.2 e t U₀)

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
