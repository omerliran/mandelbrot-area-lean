module

public import MandelbrotArea.LandingContact
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Divisibility of records in a nested sequence of real returns
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

open Renorm.RealBounds
open MandelbrotArea.Rigidity.Segment.Records
open scoped ComplexConjugate
variable {s t d₀ : ℝ}

public lemma rows_dvd (u : Row t p) (w : Row t q) (l : p ≤ q) : p ∣ q := by
  rcases u.level with h|h
  · rw [h]; exact one_dvd _
  rcases w.level with d|d
  · have := u.pos
    rw [show p=q by omega]
  exact Doubling.periods_dvd u.infinite h d l

public lemma compare_phase (u : Row t p) (e : p ∣ i) (v : ¬p ∣ j) :
    Q t (i+1) < Q t (j+1) := by
  rcases u.level with h|h
  · exact (v (by rw [h];exact one_dvd _)).elim
  have d := Doubling.strict_visits u.infinite h e v
  simp only [Q_norm] at d
  rw [Q_next,Q_next]
  exact add_lt_add_left (sq_lt_sq.mpr d) _

public lemma mark_in (h : Row t q) (v : i < q) :
    Segment.mark q i t ∈ RealBounds.tile t q (q-(i+1)+1) := by
  obtain ⟨z,k⟩ := (distinguished h).exists
  rw [Segment.identify k v,show q-(i+1)+1=q-i by omega]
  exact k.inside h (by omega) (by omega)

public theorem mark_order (u : Row t p) (w : Row t q)
    (d : p ≤ q) (l : i < q) (m : j < q) (e : p ∣ i+1) (v : ¬p ∣ j+1) :
    Segment.mark q i t < Segment.mark q j t := by
  have a := rows_dvd u w d
  have h := Nat.dvd_sub a e
  have k : ¬p ∣ q-(j+1) := by
    intro r
    exact v (by simpa only [Nat.sub_sub_self m] using Nat.dvd_sub a r)
  have b := dvd_add h a
  have y : ¬p ∣ q-(j+1)+q := fun r ↦ k (by simpa using Nat.dvd_sub r a)
  refine (mark_in w l).2.trans_lt (lt_of_lt_of_le ?_ (mark_in w m).1)
  rw [hi,lo,show q-(j+1)+1+q=q-(j+1)+q+1 by omega,
    show q-(i+1)+1+q=q-(i+1)+q+1 by omega]
  exact max_lt (lt_min (compare_phase u h k) (compare_phase u h y))
    (lt_min (compare_phase u b k) (compare_phase u b y))

public theorem record_dvd (u : Row t p) (w : Row t q)
    (l : p ≤ i+1) (m : i < q) (h : Low (tags q t) i) : p ∣ i+1 := by
  by_contra v
  have e := u.pos
  have r : p < i+1 := lt_of_le_of_ne l (fun e ↦ v (e ▸ dvd_refl _))
  exact (h (p-1) (by omega)).not_gt
    (mark_order u w (by omega) (by omega) m
      (show p ∣ p-1+1 by rw [Nat.sub_add_cancel e]) v)

public theorem contact_dvd (u : Row t p) (w : Row t q)
    (l : p ≤ i+1) (m : i < q) (k : Segment.Touch q i t R s) : p ∣ i+1 :=
  record_dvd u w l m (real_record w m k)

end Landing

end
end MandelbrotArea.Periods.Ramified
