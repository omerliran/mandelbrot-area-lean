module

public import MandelbrotArea.SurgeryCascadeSeparation
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# The return producing any fixed gain has a companion before the next derivative record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


open Punctures.Contacts

public lemma positive (s : c ∉ attracting) (n : ℕ) : 0 < dist (critical (n+1) c) c := by
  rw [Gap.square_distance]
  exact sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))

public theorem gain (a : 1 ≤ A) (e : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ m, Low c A (n+1+m) →
        ¬Separated c (n+1) m (K*dist (critical (n+1) c) c) := by
  obtain ⟨L,l,u⟩ := Gap.Local.quiet_scaled (show 1 ≤ 2*A by linarith only [a]) e
  have q := one_pos.trans_le a
  have b := one_pos.trans_le l
  let K := 32768*A*L+1
  have k : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K,k,?_⟩
  intro c s y
  filter_upwards [u s y (by positivity : 0 < 4096*A)] with n f
  intro v m h t
  have p := positive s.2 n
  have j := (t.mono (le_mul_of_one_le_left p.le k)).derivative s.2 q p h le_rfl
  apply v.not_gt (f (le_of_mul_le_mul_left _ p) (t.scaled s.2 q
    (mul_pos (one_pos.trans_le k) p) h (by unfold K;linarith only [p])))
  linarith only [j]

public theorem companion (a : 1 ≤ A) (e : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ m, Low c A (n+1+m) →
        ∃ i < m, min (‖critical i c‖^2) (‖critical (n+1+i) c‖^2) <
          K*‖critical n c‖^2 := by
  obtain ⟨K,k,t⟩ := gain a e
  refine ⟨K,k,?_⟩
  intro c s y
  filter_upwards [t s y] with n f
  intro v m h
  by_contra! j
  apply f v m h
  rw [Gap.square_distance]
  refine ⟨fun i u ↦ (le_min_iff.mp (j i u)).1,?_⟩
  intro i u
  have b := (le_min_iff.mp (j i u)).2
  rw [critical_eq,critical_eq,← iterate_add_apply,← critical_eq,← critical_eq,add_comm i]
  exact b

end Cascade

end
end MandelbrotArea.Periods.Surgery
