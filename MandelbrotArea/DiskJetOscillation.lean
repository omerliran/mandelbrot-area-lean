module

public import MandelbrotArea.DiskJetOrder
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
# Failure of center coverage forces oscillating integer coefficients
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

open Renorm.RealBounds Segment.Radical
variable {s t D₀ : ℝ} {σ : ℕ → ℝ}

@[expose] public def Oscillates (ε : ℕ → ℤ) (i : ℕ) :=
  (∃ᶠ n in atTop, 0 < entries ε i n) ∧ (∃ᶠ n in atTop, entries ε i n < 0)

public lemma oscillates_iff {ε : ℕ → ℤ} : Oscillates ε i ↔ ¬ OneSign ε i := by
  simp only [Oscillates,OneSign,not_or,not_eventually,not_le,and_comm]

public theorem oscillates_of_radius (h : Row t q) (k : Shadow t q (quad t z))
    (l : 0 < j) (b : j < q) (d : t < D₀) (u : D₀ ≤ 0)
    (v : ∀ x < D₀, valid (word h.record.root q) (q-j) x)
    (e : Ramified.radius t z q j < D₀-t) :
    Oscillates (letters h.record.root q) (q-j) := by
  rw [Ramified.radius,shadow_at h k l (Nat.add_sub_of_le b.le)] at e
  exact oscillates_iff.mpr fun x ↦ e.not_ge
    (radical_reach h (by omega) (by omega) d u v x)

/-- A relative gap with the shorter real obstructions forces
infinitely many terms of each sign at every sufficiently large return. -/
public theorem sign_obstruction (s : InfiniteReturns (t:ℂ)) (h : ¬ Ample (t:ℂ))
    (l : 0 < j) (e : 0 < ε) :
    ∀ᶠ q in atTop, ∀ w : Row t q, ∀ D : ℝ, D ≤ 0 →
      (1+ε)*(w.record.root-t) ≤ D-t →
      (∀ x < D, valid (word w.record.root q) (q-j) x) →
      Oscillates (letters w.record.root q) (q-j) := by
  obtain ⟨r,b,v⟩ := synchronized s h j (by norm_num : (0:ℝ) < 32) (half_pos e)
  filter_upwards [small_rows s b,eventually_gt_atTop j] with q x m w D a y g
  obtain ⟨z,p,r₀,_,k,i,_,u⟩ := on_row w
  have z₀ : ‖(z:ℂ)‖ < r := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact r₀.trans_lt (x w)
  have a₀ := sub_pos.mpr w.record.leg.lt
  have d := sub_pos.mp ((show 0 < (1+ε)*(w.record.root-t) by positivity).trans_le y)
  refine oscillates_of_radius w k l m d a g ((v m i z₀ u).trans_lt (lt_of_lt_of_le ?_ y))
  have j₀ := mul_le_mul_of_nonneg_left (reach_le w k) (by positivity : 0 ≤ 1+ε/2)
  exact j₀.trans_lt (mul_lt_mul_of_pos_right (by linarith) a₀)

public theorem twice_obstruction (s : InfiniteReturns (t:ℂ)) (h : ¬ Ample (t:ℂ))
    (l : 0 < j) (e : 0 < ε) :
    ∀ᶠ q in atTop, ∀ w : Row t q, ∀ {p}, ∀ u : Row t p, p ≤ q → q-j < 2*p →
      (1+ε)*(w.record.root-t) ≤ u.record.root-t →
      Oscillates (letters w.record.root q) (q-j) := by
  filter_upwards [sign_obstruction s h l e] with q a w p u m d y
  exact a w _ (Segment.Radical.nonpositive u.record.hit) y
    (twice_valid u w m d (Nat.sub_le _ _))

/-- No restriction on how many exceptional initial orders are needed,
and no hypothesis on the relative sizes of neighboring coefficients. -/
public theorem sign_coverage (l : 0 < j) (e : 0 < ε)
    (v : ∃ᶠ q in atTop, ∃ w : Row t q, ∃ p, ∃ u : Row t p, p ≤ q ∧ q-j < 2*p ∧
      (1+ε)*(w.record.root-t) ≤ u.record.root-t ∧
      OneSign (letters w.record.root q) (q-j)) : Ample (t:ℂ) := by
  obtain ⟨_,w,_⟩ := v.exists
  by_contra h
  obtain ⟨q,⟨w,p,u,m,d,y,s⟩,k⟩ :=
    (v.and_eventually (twice_obstruction w.infinite.infinite h l e)).exists
  exact oscillates_iff.mp (k w u m d y) s

public theorem doubling_oscillation (s : InfiniteReturns (t:ℂ)) (h : ¬ Ample (t:ℂ))
    (N : ℕ) (e : 0 < ε) :
    ∀ᶠ q in atTop, ∀ w : Row t q, ∀ {p}, ∀ u : Row t p, q = 2*p →
      (1+ε)*(w.record.root-t) ≤ u.record.root-t →
      ∀ j, 0 < j → j ≤ N → Oscillates (letters w.record.root q) (q-j) := by
  have a := (finite_Icc 1 N).eventually_all (l:=atTop)
    (p:=fun j q ↦ ∀ w : Row t q, ∀ {p}, ∀ u : Row t p, p ≤ q → q-j < 2*p →
      (1+ε)*(w.record.root-t) ≤ u.record.root-t →
      Oscillates (letters w.record.root q) (q-j))
  filter_upwards [a.mpr (fun _ u ↦ twice_obstruction s h u.1 e)] with q k w p u y g j r d
  have := u.pos
  exact k j ⟨r,d⟩ w u (by omega) (by omega) g

end Landing

end
end MandelbrotArea.Periods.Ramified
