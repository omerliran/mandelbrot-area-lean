module

public import MandelbrotArea.SurgeryYoungerShift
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
# Two low derivative times force a nearby critical point whenever the intermediate gain is large
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


open Ramified.Landing.FullPull

open Contacts

public theorem nearby (a : 1 ≤ A) (e : 0 < δ) (u : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ gain c n → ‖dyn c (n+1)‖ ≤ B →
        ∀ m, Low c A m → Low c A (n+1+m) →
        ∃ z, Earlier c m z ∧ dist z c < K*dist (critical (n+1) c) c := by
  obtain ⟨L,l,t⟩ := Gap.Local.quiet_scaled (show 1 ≤ 2*A by linarith only [a]) e
  obtain ⟨C,v,g⟩ := far a
  have o := one_pos.trans_le l
  refine ⟨C*(9*L*B+1),by positivity,?_⟩
  intro c s w
  filter_upwards [t s w u] with n h
  intro b k m p q
  by_contra! j
  apply b.not_gt (h k (scaled s.2 (zero_le_one.trans a) o.le q k (g s.2 p ?_)))
  intro z y
  rw [← mul_assoc]
  exact j z y

public theorem Only.gain (l : Only c H δ m) (s : c ∉ attracting) (e : 0 < δ)
    (p : 1 < period H) : δ ≤ Contacts.gain c (period H-1) := by
  let n := period H-1
  have q : n+1 = period H := Nat.sub_add_cancel (period_pos H)
  have b : period (closest c (n-1)) ≤ n := (closest_spec c (n-1)).1.trans (by omega)
  have z : (1+δ)*dist c (central H).val ≤ proximity c (n-1) := by
    by_contra! j
    have y := l (closest c (n-1)) (by omega) j
    omega
  have v : proximity c n ≤ dist c (central H).val := (closest_spec c n).2 H q.ge
  change δ ≤ proximity c (n-1)/proximity c n-1
  rw [le_sub_iff_add_le,le_div_iff₀ (proximity_pos s n),add_comm]
  exact (mul_le_mul_of_nonneg_left v (by positivity)).trans z

end Younger

end
end MandelbrotArea.Periods.Surgery
