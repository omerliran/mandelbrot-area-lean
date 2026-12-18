module

public import MandelbrotArea.LandingCutoff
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
# Real contacts on tails with many initial steps removed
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

/-- A shorter real contact before the center of another return has
period strictly larger than that return and divisible by it. -/
public theorem before (u : Row t p) (w : Row t q)
    (l : p ≤ q) (v : i < q) (k : Segment.Touch q i t R s)
    (d : R ≤ u.record.root-t) : p < i+1 ∧ p ∣ i+1 := by
  suffices p < i+1 from ⟨this,contact_dvd u w this.le v k⟩
  by_contra! a
  obtain ⟨m,g,e,b,f⟩ := (same_touch u w l (by omega : i < p)).mp k
  have y := real_contact u e (by omega) b m f
  have j : u.record.root ≤ s := y.elim LT.lt.le (fun h ↦ h.1.le)
  rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at m
  exact (m.trans_le d).not_ge (by linarith only [j,le_abs_self (s-t)])

public lemma proper_divisor (u : p ∣ q) (v : p ∣ i) (l : i < q) :
    i+p ≤ q := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub u v)
  omega

public theorem complex_if_twice (u : Row t p) (w : Row t q) (e : q = 2*p)
    (v : i < q-1) (k : Segment.Touch q i t R z)
    (d : R ≤ u.record.root-t) : conj z ≠ z := by
  intro l
  have j := congrArg Complex.im l
  rw [Complex.conj_im] at j
  have f : z = (z.re:ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im];linarith)
  rw [f] at k
  obtain ⟨a,b⟩ := before u w (by omega) (by omega) k d
  have g := proper_divisor (rows_dvd u w (by omega)) b (by omega)
  omega

public lemma tail_touch (w : Row t q) (h : Shadow t q (quad t z)) (m : j < q)
    (d : Ramified.radius t z q j < R) :
    ∃ i, j+i < q ∧ ∃ u, Segment.Touch q i t R u := by
  have e := remains (shadow_ends w h) m.le
  have y := (positive w.infinite.infinite (by omega : 0 < q-j) e).trans d
  have x : Route.Collision t ((quad (t:ℂ))^[j] z) (q-j) R :=
    not_not.mp (mt (Route.continues_iff y e).mpr (fails (by omega) d))
  obtain ⟨b,i,F,u,o,l,g,a,v,k⟩ := x
  refine ⟨i,by omega,u,v,F,g,?_,k⟩
  rw [a,← iterate_add_apply]
  exact shadow_at w h (by omega) (by omega)

/-- The same base point, with any fixed number of steps removed,
works for all radii in the indicated range. -/
public theorem removed (s : InfiniteReturns (t:ℂ)) (k : ¬ Ample (t:ℂ))
    (a : 0 < ε) (j : ℕ) :
    ∀ᶠ q in atTop, ∀ w : Row t q, ∀ R, (1+ε)*(w.record.root-t) ≤ R →
      ∃ i, j+i < q ∧ ∃ u, Segment.Touch q i t R u := by
  obtain ⟨r,b,v⟩ := synchronized s k j (by norm_num : (0:ℝ) < 32) (half_pos a)
  filter_upwards [small_rows s b,eventually_gt_atTop j] with q x m w R y
  obtain ⟨z,p,l,_,h,e,_,g⟩ := on_row w
  have u : ‖(z:ℂ)‖ < r := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact l.trans_lt (x w)
  refine tail_touch w h m ((v m e u g).trans_lt (lt_of_lt_of_le ?_ y))
  have i := mul_le_mul_of_nonneg_left (reach_le w h) (by positivity : 0 ≤ 1+ε/2)
  exact i.trans_lt (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr w.record.leg.lt))

/-- Symmetric contacts on every scale between two real return centers. -/
public theorem paired_gap (s : InfiniteReturns (t:ℂ)) (k : ¬ Ample (t:ℂ))
    (a : 0 < ε) (j : ℕ) :
    ∀ᶠ q in atTop, ∀ w : Row t q, ∀ {p}, ∀ u : Row t p, q = 2*p →
      ∀ R, (1+ε)*(w.record.root-t) ≤ R → R ≤ u.record.root-t → R ≤ 2 →
      ∃ i, j+(i+1) < q ∧ ∃ z, Segment.Touch q i t R z ∧ FirstHit z i ∧
        conj z ≠ z ∧ R ≤ Route.reach * dist z t ∧ Segment.Touch q i t R (conj z) := by
  filter_upwards [removed s k a (j+1)] with q v w p u d R b l m
  obtain ⟨i,g,z,e⟩ := v w R b
  have h : i < q-1 := by omega
  have w₀ := complex_if_twice u w d h e l
  have y := e.location w (left_mem_Icc.mpr w.record.leg.lt.le) h m
  refine ⟨i,by omega,z,e,y.1,y.2.resolve_left ?_⟩
  rintro ⟨x,rfl,_⟩
  exact w₀ (Complex.conj_ofReal x)

end Landing

end
end MandelbrotArea.Periods.Ramified
