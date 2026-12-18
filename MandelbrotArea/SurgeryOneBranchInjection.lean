module

public import MandelbrotArea.SurgeryOneBranchPrescribed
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
# All close dynamic roots give distinct centers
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


@[expose] public def Close (c : ℂ) (m : ℕ) (L : ℝ) :=
  {z | Earlier c m z ∧ Near c m L z}

public lemma distinct (s : c ∉ attracting) (e : 0 < δ) (U₀ : Stage c H m δ)
    (v : i < m) (v' : j < m)
    (b : Pull c ((1+δ)*dist c (central H).val) i f)
    (b' : Pull c ((1+δ)*dist c (central H).val) j g)
    (t : period G = period H+i+1) (t' : period G = period H+j+1)
    (z : dist c (central G).val < (1+δ)*dist c (central H).val)
    (x : critical (period H) (central G).val = f (central G).val)
    (x' : critical (period H) (central G).val = g (central G).val) : f c = g c := by
  have h : i = j := by omega
  subst j
  have d := center_dist_pos s H
  exact b.unique b' U₀.initial (by have := U₀.short; omega) (by rwa [mem_ball,dist_comm])
    (x.symm.trans x') (mem_ball_self (by positivity))

public theorem injection (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A)
    (e : 0 < δ) (t : δ ≤ 1) (v : 1 ≤ L) :
    ∀ᶠ p in atTop, ∀ (H : ↑components) (m : ℕ), period H = p → Low c A (p+m) →
      Stage c H m δ → ∃ F : ↥(Close c m L) → ↑components, Injective F ∧
        ∀ z, dist c (central (F z)).val < (1+δ)*dist c (central H).val ∧
          ∃ i < m, (quad c)^[i] z.val = 0 ∧ period (F z) = p+i+1 := by
  filter_upwards [prescribed s w a e t v] with p d
  rintro H m rfl h U₀
  have b := center_dist_pos s.2 H
  have data (z : ↥(Close c m L)) : ∃ (i : ℕ) (g : ℂ → ℂ) (G : ↑components),
      i < m ∧ (quad c)^[i] z.val = 0 ∧
      Pull c ((1+δ)*dist c (central H).val) i g ∧ g c = z.val ∧
      period G = period H+i+1 ∧ dist c (central G).val < (1+δ)*dist c (central H).val ∧
      critical (period H) (central G).val = g (central G).val := by
    obtain ⟨i,l,f⟩ := z.property.1
    obtain ⟨g,k,u⟩ := moving U₀.initial (by have := U₀.short; omega) f (by positivity)
    obtain ⟨G,r⟩ := d H m rfl h U₀ i l g k (u.symm ▸ z.property.2)
    exact ⟨i,g,G,l,f,k,u,r⟩
  choose i g F l f k u q y x using data
  refine ⟨F,?_,fun z ↦ ⟨y z,i z,l z,f z,q z⟩⟩
  intro z z' r
  have T := distinct s.2 e U₀ (l z) (l z') (k z) (k z') (q z) (by rw [r,q]) (y z)
    (x z) (by rw [r,x])
  exact Subtype.ext ((u z).symm.trans (T.trans (u z')))

end OneBranch

end
end MandelbrotArea.Periods.Surgery
