module

public import MandelbrotArea.RescaleRetreatWindow
public import MandelbrotArea.RescaleLocal
public import MandelbrotArea.ReturnClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Removing the final generations near a small value
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- No preimage at an order strictly below k lies in the open disk. -/
@[expose] public def Free (c z : ℂ) (k : ℕ) (D : ℝ) :=
  ∀ y, Earlier c k y → D ≤ dist z y

public lemma advance (s : c ∈ exceptional) (p : 0 < d) (u : 0 < i)
    (F : Free c z i d) (q : 0 < β) (b : β ≤ 1/10^9) (v : 10^18*β ≤ R)
    (g : R < ‖(quad c)^[i] z‖) : Free c z (i+1) (β*d) := by
  rintro y ⟨j,l,e⟩
  have h : β*d ≤ d := mul_le_of_le_one_left p.le (by linarith only [b])
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
  · exact h.trans (F y ⟨_,t,e⟩)
  by_contra! k
  have D := mul_le_mul_of_nonneg_right b p.le
  have C : ∀ a < j, ∀ x ∈ ball y (d/2), (quad c)^[a] x ≠ 0 := by
    intro a t x m r
    linarith only [F x ⟨_,t,r⟩,dist_triangle z y x,k,D,mem_ball.mp m,dist_comm x y,p]
  let t := Rigidity.safe (d/2)
  have V : MapsTo ((quad c)^[j]) (ball y t)
      (closedBall ((quad c)^[j] y) (10^9)) := by
    intro x m
    rw [mem_closedBall,e,dist_zero_right]
    have W := displaced s e (half_pos p) C m (Nat.sub_lt u (by decide : 0 < 1))
    rw [← Nat.sub_add_cancel u,iterate_succ_apply',quad]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) W 2,show ‖c‖ ≤ 2 from critical_bound s.1 0]
  have M : z ∈ ball y t := by
    rw [mem_ball]
    unfold t Rigidity.safe
    linarith only [k,D,p]
  have A := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((iterate_entire c j).mono (subset_univ _)).differentiableOn V M
  rw [e,dist_zero_right] at A
  apply g.not_ge
  apply A.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (Rigidity.safe_pos (half_pos p))]
  unfold Rigidity.safe
  linarith only [k,mul_le_mul_of_nonneg_right v p.le,mul_pos q p]

public lemma separation (s : c ∈ exceptional) (l : i < n) (w : n ≤ i+m)
    (g : ‖(quad c)^[n] z‖ ≤ 1/(16*6^m)) :
    1/(16*6^m) < ‖(quad c)^[i] z‖ := by
  obtain ⟨j,a⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from l)
  have v : (1:ℝ)/(16*6^m) ≤ 1/(16*6^j) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
  by_contra! f
  apply s.2
  refine mem_iUnion.mpr ⟨_,Folds.capture_pair s.1 _ (f.trans v) ?_⟩
  rw [← iterate_add_apply,show j+1+i=n by omega]
  exact g.trans v

/-- At a small final value, clearance through all except m of the earlier
orders automatically gives clearance through every earlier order. -/
public theorem delay (m : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c z : ℂ} {n j : ℕ} {d : ℝ},
      c ∈ exceptional → 0 < j → n ≤ j+m → 0 < d → Free c z j d →
      ‖(quad c)^[n] z‖ ≤ 1/(16*6^m) → Free c z n (α*d) := by
  induction m with
  | zero =>
    refine ⟨1,one_pos,le_rfl,?_⟩
    rintro _ _ _ _ _ _ _ i _ f _ y ⟨a,l,e⟩
    rw [one_mul]
    exact f y ⟨a,by omega,e⟩
  | succ m ih =>
    obtain ⟨α,p,u,H⟩ := ih
    let R : ℝ := 1/(16*6^(m+1))
    let β := min (1/10^9) (R/10^18)
    have b : 0 < β := by unfold β R;positivity
    have h : β ≤ 1/10^9 := min_le_left _ _
    have v : 10^18*β ≤ R := (le_div_iff₀' (by norm_num)).mp (min_le_right _ _)
    have o : α*β ≤ 1 := (mul_le_of_le_one_left b.le u).trans (by linarith only [h])
    refine ⟨α*β,mul_pos p b,o,?_⟩
    intro c z n j d s q l t f g
    rcases le_or_gt n j with w|w
    · rintro y ⟨i,a,e⟩
      exact (mul_le_of_le_one_left t.le o).trans (f y ⟨i,a.trans_le w,e⟩)
    have C := advance s t q f b h v (separation s w l g)
    rw [mul_assoc]
    apply H s (Nat.succ_pos j) (by omega) (mul_pos b t) C
    exact g.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) (by norm_num)))

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
