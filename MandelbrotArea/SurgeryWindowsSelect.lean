module

public import MandelbrotArea.SurgeryWindowsData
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
# Descending until no earlier center remains inside a concentric enlargement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Windows

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks Punctures.Contacts
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public theorem select (p : 0 < η) (q : ℕ) (I : Finset ℕ) (l : I.card ≤ q)
    (t : Cluster.Nearest c (period H) H)
    (x : (1+η)^(q+1)*dist c (central H).val ≤ R)
    (u : ∀ G : ↑components, period G < period H → dist c (central G).val < R →
      period G ∈ I) :
    ∃ G : ↑components, Cluster.Nearest c (period G) G ∧ period G ≤ period H ∧
      (1+η)*dist c (central G).val ≤ R ∧
      Schottky.clear c ((1+η)*dist c (central G).val) (period G-1) := by
  induction q generalizing I H with
  | zero =>
    rw [zero_add,pow_one] at x
    refine ⟨H,t,le_rfl,x,?_⟩
    by_contra! h
    obtain ⟨G,_,a,b⟩ := previous h
    have z := Finset.card_pos.mpr ⟨_,u G a (b.trans_le x)⟩
    omega
  | succ q ih =>
    have a : (1+η)*dist c (central H).val ≤ R := by
      rw [pow_succ,mul_assoc] at x
      exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [p]))).trans x
    by_cases h : Schottky.clear c ((1+η)*dist c (central H).val) (period H-1)
    · exact ⟨H,t,le_rfl,a,h⟩
    obtain ⟨G,g,y,b⟩ := previous h
    have v := u G y (b.trans_le a)
    have o : (I.erase (period G)).card ≤ q := by
      rw [Finset.card_erase_of_mem v]
      omega
    have e : (1+η)^(q+1)*dist c (central G).val ≤ R := by
      rw [pow_succ,mul_assoc] at x
      exact (mul_le_mul_of_nonneg_left b.le (by positivity : 0 ≤ (1+η)^(q+1))).trans x
    obtain ⟨F,m,j,w,z⟩ := ih _ o g e (fun F n d ↦ Finset.mem_erase.mpr
      ⟨n.ne,u F (n.trans y) d⟩)
    exact ⟨F,m,j.trans y.le,w,z⟩

end Windows

end
end MandelbrotArea.Periods.Surgery
