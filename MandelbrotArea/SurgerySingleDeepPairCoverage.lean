module

public import MandelbrotArea.SurgerySingleDeepPair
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
# A two-period coverage criterion requiring no orbit separation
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


public theorem pair_coverage (s : c ∈ exceptional) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (q : ℕ)
    (h : ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
      Low c A (p+m) ∧ Stage c H m δ ∧ Pair c H m δ ∧
      ∀ i < m, ∀ g, Pull c ((1+δ)*dist c (Periods.central H).val) i g →
        Sites c ((1+δ)*dist c (Periods.central H).val) p q g) :
    Ample c := by
  by_contra w
  obtain ⟨K,_,d⟩ := pair s w a e t
  obtain ⟨p,⟨H,m,r,u,y,z,b⟩,f⟩ := (h.and_eventually (d q)).exists
  obtain ⟨i,l,g,v,_,_,n,_⟩ := f H m r u y z
  rw [← r] at b
  exact n (b i l g v)

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
