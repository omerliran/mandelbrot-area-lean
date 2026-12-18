module

public import MandelbrotArea.InverseDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Backward invariance inside a compact holomorphic image

Enlarge the derivative at each point along a finite orbit while keeping
the perturbed maps inside the domain. Schwarz's inequality bounds the
product uniformly, so some iterate has uniformly small derivative on the compact core.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


variable {D K : Set ℂ} {Q : ℂ → ℂ} {R : ℝ}

/-- The image lies in a compact subset of a bounded open set. -/
public structure StrictImage (D K : Set ℂ) (Q : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  bd : D ⊆ ball 0 R
  op : IsOpen D
  compact : IsCompact K
  sub : K ⊆ D
  hol : DifferentiableOn ℂ Q D
  maps : MapsTo Q D K

namespace StrictImage

variable (h : StrictImage D K Q R)
include h

public lemma self : MapsTo Q D D := h.maps.mono_right h.sub

public lemma diam {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : ‖x-y‖ ≤ 2*R := by
  linarith [norm_sub_le x y,mem_ball_zero_iff.mp (h.bd hx),mem_ball_zero_iff.mp (h.bd hy)]

private lemma grow {δ : ℝ} (p : 0 < δ) (b : thickening δ K ⊆ D)
    {y : ℂ} (e : y ∈ D) (n : ℕ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G D ∧ MapsTo G D D ∧ G y = Q^[n] y ∧
      deriv G y = (1 + (↑(δ / (4*R)) : ℂ))^n * deriv (Q^[n]) y := by
  induction n with
  | zero => exact ⟨id,differentiableOn_id,mapsTo_id _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨G,hG,mG,g,d⟩ := ih
    let ε := δ / (4*R)
    have r := h.pos
    have ep : 0 < ε := by unfold ε; positivity
    let F := fun z ↦ Q z + (ε:ℂ) * (Q z - Q (G y))
    have hf : DifferentiableOn ℂ F D :=
      h.hol.add ((h.hol.sub_const _).const_mul _)
    have mf : MapsTo F D D := by
      intro z hz
      apply b
      refine mem_thickening_iff.mpr ⟨_, h.maps hz, ?_⟩
      rw [dist_eq_norm,show F z - Q z = (ε:ℂ) * (Q z - Q (G y)) by unfold F; abel,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ep]
      calc
        _ ≤ ε * (2*R) := mul_le_mul_of_nonneg_left (h.diam (h.self hz) (h.self (mG e))) ep.le
        _ = δ/2 := by unfold ε; field_simp; norm_num
        _ < δ := by linarith
    have hy := h.hol.differentiableAt (h.op.mem_nhds (mG e))
    have df : deriv F (G y) = (1 + (ε:ℂ))*deriv Q (G y) := by
      rw [add_mul,one_mul]
      exact (hy.hasDerivAt.add ((hy.hasDerivAt.sub_const _).const_mul _)).deriv
    refine ⟨F ∘ G,hf.comp hG mG,mf.comp mG,?_,?_⟩
    · simp only [F,comp_apply,sub_self,mul_zero,add_zero,g,iterate_succ_apply']
    rw [deriv_comp _ (hf.differentiableAt (h.op.mem_nhds (mG e)))
      (hG.differentiableAt (h.op.mem_nhds e)),df,d,g,iterate_succ',
      deriv_comp _ (h.hol.differentiableAt (h.op.mem_nhds (h.self.iterate n e)))
        ((h.hol.iterate h.self n).differentiableAt (h.op.mem_nhds e)),pow_succ]
    unfold ε
    ring

public lemma contracts {a : ℝ} (pa : 0 < a) :
    ∃ n : ℕ, ∀ y ∈ K, ‖deriv (Q^[n]) y‖ < a := by
  obtain ⟨δ,p,b⟩ := h.compact.exists_thickening_subset_open h.op h.sub
  have r := h.pos
  have u : 1 < 1 + δ / (4*R) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨n,g⟩ := pow_unbounded_of_one_lt (2*R/δ / a) u
  refine ⟨n,fun y hy ↦ ?_⟩
  obtain ⟨G,hG,mG,_,d⟩ := h.grow p b (h.sub hy) n
  have l : ball y δ ⊆ D := fun z hz ↦ b (mem_thickening_iff.mpr ⟨y,hy,hz⟩)
  have q : MapsTo G (ball y δ) (closedBall (G y) (2*R)) :=
    fun _ hz ↦ mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.diam (mG (l hz)) (mG (h.sub hy)))
  have w := Complex.norm_deriv_le_div_of_mapsTo_ball (hG.mono l) q p
  rw [d,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans u)] at w
  exact lt_of_mul_lt_mul_left (w.trans_lt ((div_lt_iff₀ pa).mp g))
    (pow_nonneg (zero_le_one.trans u.le) _)

public theorem attracts {y : ℂ} (e : y ∈ D) (q : Q y = y) : ‖deriv Q y‖ < 1 := by
  have k : y ∈ K := q ▸ h.maps e
  obtain ⟨n,g⟩ := h.contracts zero_lt_one
  have d : ∀ m : ℕ, deriv (Q^[m]) y = (deriv Q y)^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ,deriv_comp _ ((h.hol.iterate h.self m).differentiableAt
        (h.op.mem_nhds (h.self e))) (h.hol.differentiableAt (h.op.mem_nhds e)),q,ih,pow_succ]
  specialize g y k
  rw [d,norm_pow] at g
  exact lt_of_not_ge (fun w ↦ (not_le_of_gt g) (one_le_pow₀ w))

end StrictImage

end
end MandelbrotArea.Periods.Renorm
