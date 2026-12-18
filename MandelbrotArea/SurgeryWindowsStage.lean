module

public import MandelbrotArea.SurgeryWindowsSelect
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
# Realizing a stage from a period count near a nearest center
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

@[expose] public def Young (c : ℂ) (n : ℕ) (R : ℝ) :=
  ∀ G : ↑components, period G ≤ n → dist c (central G).val < R → n < 2*period G

public theorem stage (s : c ∉ attracting) (p : 0 < η) (v : δ ≤ 1)
    (k : (1+η)^(q+1) ≤ 1+δ) (h : Cluster.Nearest c n H)
    (I : Finset ℕ) (l : I.card ≤ q)
    (u : PeriodsIn c n ((1+δ)*dist c (central H).val) I)
    (y : Young c n ((1+δ)*dist c (central H).val)) :
    ∃ G : ↑components, period G ≤ n ∧ n < 2*period G ∧
      (1+η)*dist c (central G).val ≤ (1+δ)*dist c (central H).val ∧
      Stage c G (n-period G) η ∧ Few c G (n-period G) η (q+1) := by
  have b : Cluster.Nearest c (period H) H := ⟨le_rfl,fun _ t ↦ h.2 _ (t.trans h.1)⟩
  obtain ⟨G,g,t,a,e⟩ := select p q I l b (mul_le_mul_of_nonneg_right k dist_nonneg)
    (fun G r ↦ u G (r.le.trans h.1))
  have z := t.trans h.1
  have x := center_dist_pos s G
  have w := y G z ((lt_mul_of_one_lt_left x (by linarith only [p])).trans_le a)
  refine ⟨G,z,w,a,⟨by omega,g,e,?_⟩,I,by omega,?_⟩
  · intro x m i j r
    obtain ⟨F,rfl,d⟩ := LocalSize.hit r
    rw [mem_ball,dist_comm] at m
    have q := h.2 F ((Nat.le_of_dvd (Nat.succ_pos _) d).trans (by omega))
    linarith only [m,q,a,mul_le_mul_of_nonneg_right v (dist_nonneg (x:=c) (y:=(central H).val)),
      mul_pos p (center_dist_pos s G)]
  exact fun F _ j b ↦ u F (by omega) (b.trans_le a)

end Windows

end
end MandelbrotArea.Periods.Surgery
