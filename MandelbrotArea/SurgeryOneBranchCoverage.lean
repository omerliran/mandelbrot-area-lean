module

public import MandelbrotArea.SurgeryOneBranchCloud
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
# A single complementary branch with a bounded number of contacts suffices
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public theorem obstruction (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (b : 1 ≤ B) (k : 1 ≤ K) (q : ℕ) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p+m) →
      Phase c H m δ → Shield c H m B → ¬Pick c H m δ K q := by
  obtain ⟨n,h⟩ := cloud q e t b k
  filter_upwards [FiniteSheet.obstruction s w a b (show 0 < δ/4 by positivity)
    (by linarith only [t]) n] with p l
  exact fun _ _ f d u v g ↦ l _ _ f d v (h s.2 u v g)

public theorem coverage (s : c ∈ exceptional) (a : 1 ≤ A) (e : 0 < δ)
    (t : δ ≤ 1) (b : 1 ≤ B) (k : 1 ≤ K) (q : ℕ)
    (u : ∃ᶠ p in atTop, ∃ (H : ↑components) (m : ℕ), period H = p ∧
      Low c A (p+m) ∧ Phase c H m δ ∧ Shield c H m B ∧ Pick c H m δ K q) : Ample c := by
  by_contra w
  obtain ⟨p,⟨H,m,l,f,g,r,z⟩,v⟩ := (u.and_eventually (obstruction s w a e t b k q)).exists
  exact v H m l f g r z

end OneBranch

end
end MandelbrotArea.Periods.Surgery
