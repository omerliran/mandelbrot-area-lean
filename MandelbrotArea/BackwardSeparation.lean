module

public import MandelbrotArea.BackwardPostCount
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
# Spacing visits of a short critical orbit
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

/-- A minimum time for every return between points within twice the test radius. -/
@[expose] public def Quiet (c : ℂ) (n T : ℕ) (r : ℝ) :=
  ∀ x : ℂ, ‖x‖ ≤ 2*r → ∀ i : ℕ, 0 < i → i ≤ n → ‖(quad c)^[i] x‖ ≤ 2*r → T ≤ i

variable {T : ℕ}

public lemma Quiet.mono (h : Quiet c n T r) (p : i ≤ n) (l : s ≤ r) :
    Quiet c i T s := by
  have e : 2*s ≤ 2*r := by linarith
  exact fun x a j u k b ↦ h x (a.trans e) j u (k.trans p) (b.trans e)

public lemma Quiet.first (h : Quiet c n T r) (p : i ∈ posts c r n) :
    T ≤ i+1 := by
  obtain ⟨l,m⟩ := mem_posts.mp p
  have u := (norm_nonneg _).trans m.le
  refine h 0 (by rwa [norm_zero]) (i+1) (Nat.succ_pos _) l ?_
  simpa [iterate_succ_apply,quad,critical_eq] using m.le

public lemma Quiet.separates (h : Quiet c n T r)
    (p : i ∈ posts c r n) (q : j ∈ posts c r n) (l : i < j) :
    T ≤ j-i := by
  obtain ⟨_,m⟩ := mem_posts.mp p
  obtain ⟨a,b⟩ := mem_posts.mp q
  refine h _ m.le _ (by omega) (by omega) ?_
  rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  exact b.le

public lemma Quiet.count (h : Quiet c n T r) (t : 0 < T) :
    (posts c r n).card ≤ n/T := by
  let S := posts c r n ×ˢ Finset.range T
  let f := fun x : ℕ × ℕ ↦ x.1-x.2
  have m : MapsTo f ↑S ↑(Finset.range n) := by
    intro x a
    have v := (mem_posts.mp (Finset.mem_product.mp a).1).1
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt v)
  have p : InjOn f ↑S := by
    rintro ⟨i,a⟩ u ⟨j,b⟩ v e
    obtain ⟨x,u⟩ := Finset.mem_product.mp u
    obtain ⟨y,v⟩ := Finset.mem_product.mp v
    rw [Finset.mem_range] at u v
    have w := h.first x
    have z := h.first y
    change i-a = j-b at e
    have d : i = j := by
      rcases lt_trichotomy i j with l|l|l
      · have := h.separates x y l
        omega
      · exact l
      have := h.separates y x l
      omega
    exact Prod.ext d (show a = b by omega)
  have k := Finset.card_le_card_of_injOn f m p
  rw [Nat.le_div_iff_mul_le t]
  simpa [S] using k

end
end MandelbrotArea.Periods.Backward
