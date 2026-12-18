module

public import MandelbrotArea.SurgeryBlocksDerivative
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
# A single branch criterion at a fixed fraction of the remaining depth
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

public theorem estimate (p : 0 < δ) (a : 0 < A) (b : 1 ≤ B) (k : 1 ≤ K) (o : 0 < ℓ)
    (w : 0 < C) : ∃ M : ℝ, 0 < M ∧ ∀ {c H m}, c ∉ attracting → Stage c H m δ →
      Bound c H m δ K C → Shield c H (m/ℓ) B → Low c A (period H+m) →
      dist c (Periods.central H).val * jac H ≤ M := by
  obtain ⟨L,l,u⟩ := OneBranch.separation p w k
  obtain ⟨n,f⟩ := OneBranch.bunch p w (one_pos.trans_le k)
  obtain ⟨D,j,g⟩ := derivative a b l o
  obtain ⟨M,e,v⟩ := equal_estimate n (show 0 < δ/4 by positivity) j
  exact ⟨M,e,fun s U₀ h x y ↦ v s (f s U₀ h) (g s x y (u s U₀ h))⟩

public theorem coverage (s : c ∈ exceptional) (p : 0 < δ) (u : δ ≤ 1) (a : 0 < A)
    (b : 1 ≤ B) (k : 1 ≤ K) (o : 0 < ℓ) (q : ℕ)
    (w : ∃ᶠ i in atTop, ∃ (H : ↑components) (m : ℕ), period H = i ∧ Low c A (i+m) ∧
      Stage c H m δ ∧ Comparable c H m δ K q ∧ Shield c H (m/ℓ) B) : Ample c := by
  obtain ⟨C,v,F⟩ := OneBranch.bounded q p u k
  obtain ⟨M,j,h⟩ := estimate p a b k o (one_pos.trans_le v)
  apply Parabola.coverage s.2 j (w.mono ?_)
  rintro i ⟨H,m,rfl,t,U₀,f,y⟩
  exact ⟨H,U₀.first,(h s.2 U₀ (F s.2 U₀ f) y t).trans
    (le_mul_of_one_le_right j.le (Crowd.times_one U₀.first.1))⟩

public theorem obstruction (s : c ∈ exceptional) (w : ¬Ample c)
    (p : 0 < δ) (u : δ ≤ 1) (a : 1 ≤ A) (b : 1 ≤ B) (k : 1 ≤ K) (o : 0 < ℓ) (q : ℕ) :
    ∀ᶠ i in atTop, ∀ (H : ↑components) (m : ℕ), period H = i →
      Low c A (i+m) → Stage c H m δ → Shield c H (m/ℓ) B → ¬Comparable c H m δ K q := by
  by_contra! e
  apply w
  apply coverage s p u (one_pos.trans_le a) b k o q (e.mono ?_)
  rintro i ⟨H,m,t,f,h,y,g⟩
  exact ⟨H,m,t,f,h,g,y⟩

end Blocks

end
end MandelbrotArea.Periods.Surgery
