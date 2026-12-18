module

public import MandelbrotArea.SurgeryBlocksData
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
# The segment following the last small return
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

public theorem last (c : ℂ) (i : ℕ) (r : ℝ) : ∃ ℓ k, Last c i ℓ k r := by
  let I := (Finset.range (i+1)).filter (fun j ↦ dist (critical j c) c ≤ (r/2)^2)
  have b : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,by
    rw [critical_eq,iterate_zero_apply,dist_self]; exact sq_nonneg _⟩⟩
  let ℓ := I.max' b
  obtain ⟨t,e⟩ := Finset.mem_filter.mp (I.max'_mem b)
  have a := Finset.mem_range.mp t
  change ℓ < _ at a
  refine ⟨ℓ,i-ℓ,⟨by omega,e,?_⟩⟩
  intro k l
  by_contra! v
  have y : k+ℓ+1 ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    rw [Gap.square_distance,critical_eq,iterate_add_apply,← critical_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) v.le _
  have u : k+ℓ+1 ≤ ℓ := Finset.le_max' I _ y
  omega

namespace Last
variable (h₀ : Last c i ℓ k r)
include h₀

public lemma end_eq : (quad c)^[k] (critical ℓ c) = critical i c := by
  rw [critical_eq,← iterate_add_apply,add_comm,h₀.time,← critical_eq]

public lemma full (f : First c J r) (p : ‖critical i c‖ ≤ r/4) : J ≤ k := by
  by_contra! t
  have b := f.near t (h₀.close.trans (by linarith only [sq_nonneg r]))
  rw [h₀.end_eq] at b
  linarith only [b,p,f.pos]

public lemma first (l : ℓ = 0) : ∀ j < i, r/2 ≤ ‖critical j c‖ := by
  have b := h₀.other
  rw [l,show critical 0 c = c from rfl] at b
  have e := h₀.time
  rw [show k = i by omega] at b
  exact fun _ t ↦ by rw [critical_eq]; exact b _ t

end Last

end Blocks

end
end MandelbrotArea.Periods.Surgery
