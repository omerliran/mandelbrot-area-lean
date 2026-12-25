module

public import MandelbrotArea.DiskPullbacks
public import MandelbrotArea.AutomaticLevels
public import MandelbrotArea.TileContacts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Ray.Analytic.Log
import Ray.Koebe.Koebe

/-!
# Uniform inverse disks through several moving obstacles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Capture
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z w : ℂ} {q n i m k : ℕ} {r R δ : ℝ}
  {U V A X : Set ℂ} {f g : ℂ → ℂ}

/-- A disk of fixed radius at an iterate of x has a univalent pullback
through x that misses the given set. The time may be zero. -/
@[expose] public def Room (c x : ℂ) (r : ℝ) (A : Set ℂ) : Prop :=
  ∃ (n : ℕ) (g : ℂ → ℂ), Pullback c ((quad c)^[n] x) n r g ∧
    g 0 = x ∧ ∀ w ∈ disk, g w ∉ A

public lemma disk_affine (p : 0 < r) (e : w ∈ disk) :
    x + (r:ℂ)*w ∈ ball x r := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp e)

public lemma room_zero (c : ℂ) (p : 0 < r) (a : ∀ z ∈ ball x r, z ∉ A) :
    Room c x r A :=
  ⟨0,fun z ↦ x+(r:ℂ)*z,⟨p,fun _ _ ↦ analyticAt_const.add
    (analyticAt_const.mul analyticAt_id),fun _ _ ↦ rfl⟩,by simp,fun _ e ↦ a _ (disk_affine p e)⟩

public lemma source_bound (h : c ∈ M) (t : ‖(quad c)^[n] x‖ ≤ 3) : ‖x‖ ≤ 3 := by
  induction n generalizing x with
  | zero => exact t
  | succ n ih =>
    rw [iterate_succ_apply] at t
    have b := ih t
    have a := norm_sub_norm_le (x^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at a
    rw [quad] at b
    nlinarith [show ‖c‖ ≤ 2 from critical_bound h 0]

public lemma all_bound (h : c ∈ M) (b : Tip.bounded c x) (u : r ≤ 1)
    (l : Pullback c ((quad c)^[n] x) n r g) (e : w ∈ disk) :
    ‖g w‖ ≤ 3 := by
  apply source_bound (n := n) h
  rw [l.solves _ e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg l.pos.le]
  have t := mul_le_of_le_one_right l.pos.le (mem_ball_zero_iff.mp e).le
  linarith [show ‖(quad c)^[n] x‖ ≤ 2 from b n]

public lemma homothety (p : 0 < δ) (u : δ ≤ 1) (e : w ∈ disk) : (δ:ℂ)*w ∈ disk := by
  rw [disk,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp e)).trans_le u

public lemma shrink (l : Pullback c y n r g) (p : 0 < δ) (u : δ ≤ 1) :
    Pullback c y n (r*δ) (fun z ↦ g ((δ:ℂ)*z)) := by
  refine ⟨mul_pos l.pos p,fun z e ↦ (l.ana _ (homothety p u e)).comp
    (analyticAt_const.mul analyticAt_id),fun z e ↦ ?_⟩
  rw [l.solves _ (homothety p u e),Complex.ofReal_mul,mul_assoc]

public lemma Room.mono (a : Room c x r A) (p : 0 < R) (u : R ≤ r) : Room c x R A := by
  obtain ⟨n,g,l,d,s⟩ := a
  have b := div_pos p l.pos
  have t := (div_le_one l.pos).mpr u
  have v := shrink l b t
  rw [mul_div_cancel₀ _ l.pos.ne'] at v
  exact ⟨n,_,v,by simpa using d,fun _ e ↦ s _ (homothety b t e)⟩

public lemma shrink_into (h : c ∈ M) (b : Tip.bounded c x)
    (u : r ≤ 1) (l : Pullback c ((quad c)^[n] x) n r g) (d : g 0 = x)
    (p : 0 < R) (a : R ≤ 1) (e : w ∈ disk) :
    g (((R/12:ℝ):ℂ)*w) ∈ ball x R := by
  have j : 0 < R/12 := by positivity
  have v := schwarz_local l.ana one_pos (fun _ z ↦ all_bound h b u l z)
    (homothety j (by linarith) e)
  rw [d,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg j.le] at v
  exact mem_ball.mpr (by linarith [mul_lt_of_lt_one_right j (mem_ball_zero_iff.mp e)])

/-- Fit a second pullback inside the target of the first one.
The second forbidden set is taken at the advancing phase. -/
public lemma combine {B D : Set ℂ} (h : c ∈ M) (b : Tip.bounded c x)
    (u : r ≤ 1) (a : R ≤ 1) (l : Pullback c ((quad c)^[n] x) n r g)
    (d : g 0 = x) (s : ∀ w ∈ disk, g w ∉ A)
    (j : MapsTo ((quad c)^[n]) B D)
    (e : Room c ((quad c)^[n] x) R D) :
    Room c x (R*(r/12)) (A ∪ B) := by
  obtain ⟨m,f,v,t,k⟩ := e
  let y := (quad c)^[n] x
  let α := (r/12:ℝ)
  have p : 0 < α := div_pos l.pos (by norm_num)
  have o : α ≤ 1 := by unfold α; linarith
  let F := fun w : ℂ ↦ f ((α:ℂ)*w)
  have W := shrink v p o
  have small (w : ℂ) (e : w ∈ disk) : F w ∈ ball y r :=
    shrink_into h (b.advance n) a v t l.pos u e
  let G := fun w ↦ (F w-y)/(r:ℂ)
  have inside (w : ℂ) (e : w ∈ disk) : G w ∈ disk := by
    rw [disk,mem_ball_zero_iff]
    unfold G
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg l.pos.le,div_lt_one l.pos,← dist_eq_norm]
    exact mem_ball.mp (small _ e)
  have sol (w : ℂ) (e : w ∈ disk) : (quad c)^[n] (g (G w)) = F w := by
    rw [l.solves _ (inside w e)]
    change y + (r:ℂ)*((F w-y)/(r:ℂ)) = _
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr l.pos.ne'),add_sub_cancel]
  refine ⟨m+n,g ∘ G,⟨W.pos,fun w e ↦ (l.ana _ (inside _ e)).comp
    (((W.ana _ e).sub analyticAt_const).div_const),?_⟩,?_,?_⟩
  · intro w e
    rw [Function.comp_apply,iterate_add_apply,sol _ e,iterate_add_apply]
    exact W.solves _ e
  · simp [G,F,t,y,d]
  intro w e m
  rcases m with L|L
  · exact s _ (inside _ e) L
  have L' := j L
  rw [Function.comp_apply,sol _ e] at L'
  exact k _ (homothety p o e) L'

/-- A fixed-radius branch can avoid a finite list of phase labels.
After an arbitrary time shift, each remaining label still has the
same individual radius available. -/
public theorem simultaneous (h : c ∈ M) (p : 0 < r) (u : r ≤ 1)
    (b : ∀ x ∈ X, Tip.bounded c x)
    (t : ∀ n, MapsTo ((quad c)^[n]) X X)
    (E : ℕ → Set ℂ)
    (j : ∀ n i, MapsTo ((quad c)^[n]) (E i) (E (n+i)))
    (s : ∀ i, ∀ x ∈ X, Room c x r (E i)) (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ i, ∀ x ∈ X,
      Room c x R (⋃ l < k, E (i+l)) := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,le_rfl,fun i x _ ↦ room_zero c one_pos ?_⟩
    simp
  | succ k ih =>
    obtain ⟨R,P,a,L⟩ := ih
    have w : 0 < r/12 := by positivity
    refine ⟨R*(r/12),mul_pos P w,(mul_le_of_le_one_right P.le (by linarith)).trans a,?_⟩
    intro i x hx
    obtain ⟨n,g,l,d,gx⟩ := s (i+k) x hx
    have m : MapsTo ((quad c)^[n]) (⋃ z < k, E (i+z)) (⋃ z < k, E (n+i+z)) := by
      intro y hy
      obtain ⟨z,v,B⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨z,v,by rw [Nat.add_assoc]; exact j n (i+z) B⟩
    rw [Set.biUnion_lt_succ,union_comm]
    exact combine h (b _ hx) u a l d gx m (L (n+i) _ (t n hx))

end
end MandelbrotArea.Periods.Renorm.Capture
