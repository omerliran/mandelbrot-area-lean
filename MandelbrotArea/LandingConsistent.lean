module

public import MandelbrotArea.LandingDivisor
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
# The real backward marks agree exactly across nested returns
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

public lemma repeated_sign (h : Row t p) (v : 0 < i) (l : i < p) (k : ℕ) :
    0 < Q t (i+p*k) ↔ 0 < Q t i := by
  have a := h.nonzero i v
  have b := h.nonzero (i+p*k) (by omega)
  rcases h.signs v l with u|u
  · have x : 0 ≤ Q t i := by simpa using u 0
    exact iff_of_true ((u k).lt_of_ne b.symm) (x.lt_of_ne a.symm)
  have x : Q t i ≤ 0 := by simpa using u 0
  exact iff_of_false (u k).not_gt x.not_gt

public theorem same_mark (u : Row t p) (w : Row t q)
    (l : p ≤ q) (m : i < p) : Segment.mark q i t = Segment.mark p i t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have d := Nat.dvd_sub (rows_dvd u w l) (dvd_refl p)
    obtain ⟨k,b⟩ := d
    have x : q-(i+1) = p-(i+1)+p*k := by omega
    simp only [Segment.mark,ih (by omega),x,
      repeated_sign u (show 0 < p-(i+1) by omega) (by omega)]

public theorem same_touch (u : Row t p) (w : Row t q) (l : p ≤ q) (m : i < p) :
    Segment.Touch q i t R z ↔ Segment.Touch p i t R z := by
  unfold Segment.Touch
  rw [same_mark u w l m]

public theorem same_tail (u : Row t p) (w : Row t q)
    (h : Shadow t q (quad t z)) (l : p ≤ q) (d : i < p) :
    (quad (t:ℂ))^[q-i] z = ↑(Segment.mark p i t) := by
  rw [← same_mark u w l d]
  exact shadow_at w h (by omega) (by omega)

public theorem same_radius (u : Row t p) (w : Row t q)
    (y : Shadow t p (quad t x)) (h : Shadow t q (quad t z))
    (l : p ≤ q) (d : i < p) :
    Ramified.radius t z q (q-i) = Ramified.radius t x p (p-i) := by
  rw [Ramified.radius,Ramified.radius,same_tail u w h l d,same_tail u u y le_rfl d,
    Nat.sub_sub_self (by omega : i ≤ q),Nat.sub_sub_self d.le]

public lemma reflect_regular (l : 0 < n) (a : Regular c z n R) :
    Regular c (-z) n R := by
  obtain ⟨f,d,h⟩ := a
  refine ⟨-f,⟨fun _ p ↦ (d.ana _ p).neg,?_⟩,by simp [h]⟩
  intro t m
  obtain _|n := n
  · omega
  have u := d.ends _ m
  rw [Pi.neg_apply,iterate_succ_apply,quad,neg_sq]
  exact u

public lemma same_reach (l : 0 < n) (k : quad c z = quad c x) :
    reach c z n = reach c x n := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2 = x^2 from add_right_cancel k) with g|g
  · rw [g]
  rw [g,reach,reach]
  congr 1
  apply Set.ext
  intro R
  exact ⟨fun b ↦ by simpa using reflect_regular l (show Regular c (-x) n R from b),
    reflect_regular l⟩

public theorem drop_level (u : Row t p) (w : Row t q)
    (y : Shadow t p (quad t x)) (h : Shadow t q (quad t z)) (l : p ≤ q) :
    Ramified.radius t z q (q-p) = reach t x p := by
  have v := u.pos
  rw [Ramified.radius,Nat.sub_sub_self l]
  refine same_reach v ?_
  rw [← iterate_succ_apply' (quad (t:ℂ)) (q-p) z,show (q-p).succ=q-(p-1) by omega,same_tail u w h l (by omega)]
  exact (shadow_at u y one_pos (by omega : 1 + (p-1) = p)).symm

end Landing

end
end MandelbrotArea.Periods.Ramified
