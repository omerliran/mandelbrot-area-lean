module

public import MandelbrotArea.RimReturnGapControl
public import MandelbrotArea.RescaleRecordBase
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
# Choosing a first small derivative inside an absolute disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve
open Ramified.Landing.FullPull
open Gap
namespace VisitsAtScale
variable {η ι σ α β γ D H M r₀ κ τ : ℝ}

/-- Every earlier visit inside the prescribed disk retained some derivative. -/
@[expose] public def Protected (c : ℂ) (k : ℕ) (R : ℝ) : Prop :=
  ∀ j < k, ‖critical j c‖ ≤ R → 1 < 16*‖dyn c (j+1)‖

/-- The chart width is bounded at every earlier time, even when the
ratio between the prescribed radius and the smallest visit is unbounded. -/
public lemma width (q : 0 < R) (s : NoShort c n) (h : 16*‖dyn c n‖ ≤ 1)
    (p : dist (critical n c) c ≤ 3*R^2)
    (e : Pullback c (critical n c) n d f) (z : f 0 = c)
    (b : Protected c k R) (i : j < k) (l : j < n) :
    ‖deriv f 0‖ ≤ 64*‖critical j c‖^2 := by
  rcases le_total ‖critical j c‖ R with u|u
  · linarith only [prefix_width e z l,
      mul_le_mul_of_nonneg_right (b j i u).le (norm_nonneg (deriv f 0))]
  have g := short_radius s h e z
  linarith only [g,p,pow_le_pow_left₀ q.le u 2,sq_nonneg ‖critical j c‖]

/-- The return parameter can be fixed before choosing the disk. -/
public theorem protected_drop (h : StableDrop c n m) (s : NoShort c n)
    (b : 16*‖dyn c n‖ ≤ 1) (v : dist (critical n c) c ≤ 3*R^2)
    (z₀ : 0 < R) (A₀ : Protected c (n-m) R)
    (t : 0 < η) (a : 32768*η ≤ 1) :
    ∃ K, K^2 ≤ 3072*η*R^2 ∧ Guided c n (n-m-1) K η := by
  obtain ⟨R',f,g,v₀,Q,w,j,e,Y,z⟩ := h.marks
  have l := h.short
  obtain ⟨G,H,q⟩ := low_room Y z l.le h.gain t a
  obtain ⟨K,o,V,W⟩ := crossing_scale H q
  have D := norm_pos_iff.mpr (s.weaken l.le).nonzero
  have M₀ : K^2 ≤ 128*η*‖deriv f 0‖ := by
    apply le_of_mul_le_mul_left _ D
    linarith only [W,congrArg (fun x : ℝ ↦ η*x) (chart_size Y z),
      mul_le_mul_of_nonneg_right h.gain
        (show 0 ≤ η*‖deriv f 0‖ by positivity)]
  have B : K^2 ≤ 3072*η*R^2 := by
    linarith only [M₀,mul_le_mul_of_nonneg_left (short_radius s b Y z) t.le,
      mul_le_mul_of_nonneg_left v t.le]
  have E (i) (l' : i ≤ n-m-1) : K ≤ ‖critical i c‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have D₀ := width z₀ s b v Y z A₀ (j:=i) (by omega) (by omega)
    linarith only [M₀,D₀,mul_le_mul_of_nonneg_right a
      (norm_nonneg (deriv f 0)),norm_nonneg (deriv f 0)]
  have J : η < 1 := by linarith only [a]
  obtain ⟨u,M,F,x,X,T₀,P⟩ := slide t J l Y z Q w j e rfl H q
  have Z : n-m-1+1=n-m := by omega
  have S := cross_slope s l.le Y z H q M F X T₀ P h.cap
  rw [← Z,iterate_succ_apply'] at P
  refine ⟨K,B,by omega,o,t,J,E,by rwa [Z],
    _,f,Y,z,?_,?_,u,M,F,(crossing_size H q o V T₀ P).2⟩
  · linarith only [M₀,mul_le_mul_of_nonneg_right a (norm_nonneg (deriv f 0)),
      norm_nonneg (deriv f 0)]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr s.nonzero)
  have E := congrArg (fun x : ℝ ↦ η*x) (chart_size Y z)
  linarith only [E,W,mul_le_mul_of_nonneg_right h.cap (sq_nonneg K)]

public lemma protected_at (s : NoShort c (j+1)) (p : 0 < R) (e : ‖critical j c‖ ≤ R)
    (b : 16*‖dyn c (j+1)‖ ≤ 1) (v : Protected c j R)
    (t : 0 < η) (a : 32768*η ≤ 1) :
    ∃ i ≤ j+1, ∃ m < j, ∃ K, K^2 ≤ 3072*η*R^2 ∧ Guided c i m K η ∧
      Protected c m R := by
  obtain ⟨i,o,I,_,w,m,H⟩ := Gap.descent s b
  rw [square_distance] at w
  have B : dist (critical i c) c ≤ 3*R^2 := by
    linarith only [w,pow_le_pow_left₀ (norm_nonneg _) e 2,
      mul_le_mul_of_nonneg_right b (sq_nonneg ‖critical j c‖),
      mul_nonneg (norm_nonneg (dyn c i)) (dist_nonneg (x:=critical i c) (y:=c))]
  have J := H.pos
  have C := H.short
  obtain ⟨K,P,F⟩ := protected_drop H (s.weaken o) I B p
    (fun h v' ↦ v h (by omega)) t a
  exact ⟨i,o,_,by omega,K,P,F,fun h v' ↦ v h (by omega)⟩

public lemma selected (h : Guided c n k K η) (s : NoShort c n) (p : 0 < R)
    (l : K ≤ R) (t : 0 < κ) (a : 32768*κ ≤ 1) :
    ∃ i ≤ n, ∃ m ≤ k, ∃ B ≤ R, ∃ τ, (τ = η ∨ τ = κ) ∧ Guided c i m B τ ∧
      Protected c m R ∧ (m = k ∨ 3*B ≤ R) := by
  classical
  by_cases q : ∃ j, j < k ∧ ‖critical j c‖ ≤ R ∧ 16*‖dyn c (j+1)‖ ≤ 1
  · obtain ⟨d,b,u⟩ := Nat.find_spec q
    have N := h.short
    obtain ⟨i,o,m,W,B,P,H,V⟩ := protected_at (s.weaken (by omega)) p b u
      (fun j v x ↦ lt_of_not_ge fun y ↦ Nat.find_min q v ⟨v.trans d,x,y⟩) t a
    have U : 3*B ≤ R := by
      apply le_of_sq_le_sq _ p.le
      linarith only [P,mul_le_mul_of_nonneg_right a (sq_nonneg R),sq_nonneg R]
    exact ⟨i,by omega,m,by omega,B,by linarith only [H.pos,U],κ,.inr rfl,H,V,.inr U⟩
  exact ⟨n,le_rfl,k,le_rfl,K,l,η,.inl rfl,h,
    fun j v x ↦ lt_of_not_ge fun y ↦ q ⟨j,v,x,y⟩,.inl rfl⟩

end VisitsAtScale

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
