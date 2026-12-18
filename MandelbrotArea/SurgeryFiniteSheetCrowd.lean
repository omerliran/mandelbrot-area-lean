module

public import MandelbrotArea.SurgeryFiniteSheetCoverage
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
# Failure forces arbitrarily many same-period centers on one moving branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace FiniteSheet

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Contacts Rigidity


public lemma exact_period (l : m < period H) (h : Schottky.clear c R (period H-1))
    (j : i < m) (v : Pull c R i g) (t : x ∈ ball c R)
    (u : critical (period H) x = g x) :
    ∃ G : ↑components, period G = period H+i+1 ∧ (central G).val = x := by
  have e : critical (period H+i) x = 0 := by
    rw [critical_eq,add_comm,iterate_add_apply,← critical_eq,u]
    exact v.ends _ t
  obtain ⟨G,rfl,b⟩ := LocalSize.hit e
  refine ⟨G,?_,rfl⟩
  have d : period H ≤ period G := by
    by_contra! p
    exact h _ t _ (by have := period_pos G;omega) (central_hit G).hit
  have k := Nat.le_of_dvd (Nat.succ_pos _) b
  by_contra z
  have w := Nat.le_of_dvd (by omega : 0 < period H+i+1-period G)
    (Nat.dvd_sub b (dvd_refl _))
  omega

public theorem crowd (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (b : 1 ≤ B)
    (e : 0 < δ) (t : δ ≤ 1) (q : ℕ) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p →
      Low c A (p+m) → m < p → Cluster.Nearest c (p+m) H →
      Shield c H m B → ∀ R : ℝ, R = (1+δ)*dist c (central H).val →
      Schottky.clear c R (p-1) →
      ∃ i < m, ∃ g, Pull c R i g ∧ ¬Sites c R p q g ∧
        ∀ x ∈ ball c R, critical p x = g x →
          ∃ G : ↑components, period G = p+i+1 ∧ (central G).val = x := by
  filter_upwards [obstruction s w a b e t q] with p k
  rintro H m rfl y l n f R rfl h
  by_contra! r
  apply k H m rfl y f
  refine ⟨l,n,h,?_⟩
  intro i j g v
  by_contra d
  obtain ⟨x,u,x₀,z⟩ := r i j g v d
  obtain ⟨G,b,t⟩ := exact_period l h j v u x₀
  exact z _ b t

end FiniteSheet

end
end MandelbrotArea.Periods.Surgery
