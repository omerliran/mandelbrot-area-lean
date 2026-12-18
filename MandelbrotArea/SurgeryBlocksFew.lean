module

public import MandelbrotArea.SurgeryBlocksMultiples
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
# A bounded number of parameter periods controls the first fraction of the return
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

@[expose] public def growth (q : ℕ) := (41:ℝ)^q*(10^126*41^q)^q

public lemma growth_one (q : ℕ) : 1 ≤ growth q := by
  have h := one_le_pow₀ (n:=q) (by norm_num : (1:ℝ) ≤ 41)
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) h))

public theorem spread (s : c ∉ attracting) (p : 0 < q) (x : Point c j R)
    (v : 0 < R) (l : j < m/q) : Depths c m q (growth q*R) := by
  have h := one_le_pow₀ (n:=q) (by norm_num : (1:ℝ) ≤ 41)
  have a : 1 ≤ 10^126*(41:ℝ)^q := one_le_mul_of_one_le_of_one_le (by norm_num) h
  unfold growth
  rw [mul_assoc]
  rcases chain a q v x with t|t
  · obtain ⟨I,f,g⟩ := t
    refine ⟨I,f,?_⟩
    intro i b
    obtain ⟨o,y⟩ := g i b
    have u := Nat.div_le_self m q
    exact ⟨by omega,y.mono (le_mul_of_one_le_left (by positivity) h)⟩
  obtain ⟨i,d,k⟩ := t
  exact multiples s k p (d.trans_lt l)

@[expose] public def Few (c : ℂ) (H : ↑components) (m : ℕ) (δ : ℝ) (q : ℕ) :=
  ∃ I : Finset ℕ, I.card < q ∧ ∀ G : ↑components, period H < period G →
    period G ≤ period H+m →
    dist c (Periods.central G).val < (1+δ)*dist c (Periods.central H).val →
    period G ∈ I

public lemma Few.excludes (h₀ : Few c H m δ q) (s : c ∉ attracting)
    (e : 0 < δ) (t : δ ≤ 1) (h : Stage c H m δ)
    (r : Younger.scale (4/δ+2)*R < dist (critical (period H) c) c) :
    ¬Depths c m q R := by
  obtain ⟨I,l,g⟩ := h₀
  rintro ⟨S,u,z⟩
  let F := fun i ↦ period H + i + 1
  have y : Injective F := fun _ _ v ↦ Nat.add_left_cancel (Nat.succ.inj v)
  have a : S.image F ⊆ I := by
    intro n b
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp b
    obtain ⟨f,x,w,k⟩ := z i m
    obtain ⟨G,p,v⟩ := force s e t h f w ((mul_le_mul_of_nonneg_left k
      (zero_le_one.trans (Younger.scale_one _))).trans_lt r)
    unfold F
    rw [← p]
    exact g G (by omega) (by omega) v
  have b := Finset.card_le_card a
  rw [Finset.card_image_of_injective _ y,u] at b
  exact l.not_ge b

end Blocks

end
end MandelbrotArea.Periods.Surgery
