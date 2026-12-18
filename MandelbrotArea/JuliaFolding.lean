module

public import MandelbrotArea.RegularJulia
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The critical point is the only obstruction to injectivity

On a continuum separated from zero, take a nearby escaping value
instead of the critical value. A square root at this shifted
value distinguishes the two preimages by a continuous sign.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip

public lemma root_gap (x z w : ℂ) (b : ‖w‖ < ‖x‖^2) (d : z^2-x^2 = w) :
    ‖z+x‖-‖z-x‖ ≠ 0 := by
  intro e
  have t := norm_sub_le (z+x) (z-x)
  rw [show z+x-(z-x) = 2*x by ring,norm_mul,sub_eq_zero.mp e] at t
  norm_num at t
  rw [← d,sq_sub_sq,norm_mul,sub_eq_zero.mp e] at b
  nlinarith [norm_nonneg x]

public lemma Piece.univalent (k : Piece c K)
    (h : Recurrence.Nonrecurrent c) (a : 0 ∉ K) :
    InjOn (quad c) K := by
  obtain ⟨r,p,b⟩ := k.compact.exists_forall_le'
    (continuous_norm.pow 2).continuousOn (a:=(0:ℝ))
    (fun x hx ↦ sq_pos_of_pos (norm_pos_iff.mpr (show x ≠ 0 from fun f ↦ a (f ▸ hx))))
  obtain ⟨w,m,v⟩ := (interior_eq_empty_iff_dense_compl.mp h.empty).exists_mem_open isOpen_ball
    ⟨c,mem_ball_self p⟩
  have d : ‖c-w‖ < r := by rw [← dist_eq_norm,dist_comm]; exact v
  obtain ⟨g,u,l⟩ := h.shrinking.square_root (continuous_id.sub (continuous_const (y:=w)))
    (fun z hz ↦ sub_ne_zero.mpr (show z ≠ w from fun f ↦ m (f ▸ hz)))
  let F (x : ℂ) := ‖g (quad c x)+x‖-‖g (quad c x)-x‖
  have D : Continuous (fun x ↦ g (quad c x)) := u.comp (cont_point _ 1)
  have Q : Continuous F := (D.add continuous_id).norm.sub (D.sub continuous_id).norm
  have Z (x) (t : x ∈ K) : F x ≠ 0 := by
    apply root_gap _ _ _ (d.trans_le (b x t))
    rw [l (quad c x) (forward (k.sub t) 1)]
    simp only [Pi.sub_apply,id_eq,quad]
    ring
  intro x hx y hy f
  have A := f
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at A
  rcases A with u|u
  · exact u
  have L : F x = -F y := by
    unfold F
    rw [f,u,← sub_eq_add_neg,sub_neg_eq_add,neg_sub]
  have T := sign k.conn Q.continuousOn Z hx hy
  rw [L] at T
  nlinarith [sq_nonneg (F y)]

public lemma Piece.before (k : Piece c K)
    (h : Recurrence.Nonrecurrent c)
    (u : ∀ i < n, 0 ∉ (fun z ↦ point c z i) '' K) :
    InjOn (fun z ↦ point c z n) K := by
  induction n with
  | zero => exact injOn_id _
  | succ n ih =>
    intro x a y b d
    apply ih (fun i l ↦ u i (Nat.lt_succ_of_lt l)) a b
    apply (k.image n).univalent h (u n n.lt_succ_self)
      (mem_image_of_mem _ a) (mem_image_of_mem _ b)
    simpa only [point_step] using d

public theorem Piece.critical (k : Piece c K)
    (h : Recurrence.Nonrecurrent c) (w : K.Nontrivial) :
    ∃ n, 0 ∈ (fun z ↦ point c z n) '' K := by
  obtain ⟨x,hx,y,hy,v⟩ := w
  by_contra! a
  obtain ⟨n,t⟩ := (h.shrinking.injective_shrinks h.empty (dist_pos.mpr v)).exists
  exact (t K k (k.before h fun i _ ↦ a i) x hx y hy).false

end
end MandelbrotArea.Periods.Renorm.Julia
