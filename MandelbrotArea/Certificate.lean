module

public import MandelbrotArea.Stability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A rational certificate for an entire parameter cell

The same real recurrence bounds the error in the orbit and the error
in its divided difference. All inputs to the recurrence are rational
when the nominal parameter and initial point have rational coordinates.
-/

open Filter Metric Set Function
open scoped Topology NNReal

namespace MandelbrotArea.Periods
noncomputable section

/-- A single polynomial majorant for the orbit and the secant. -/
@[expose] public def error (a p : ℂ) (r δ : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 =>
    let e := error a p r δ n
    let v := orbit a p n
    (2 + ‖v.1‖^2 + ‖v.2‖^2 + 2*e)*e + δ

public lemma error_zero (a p : ℂ) (q : ℕ) : error a p 0 0 q = 0 := by
  induction q with
  | zero => rfl
  | succ n ih => simp [error, ih]

public lemma continuous_error {X : Type*} [TopologicalSpace X] {a p : X → ℂ} {r δ : X → ℝ}
    (ha : Continuous a) (hp : Continuous p) (hr : Continuous r) (hδ : Continuous δ)
    (q : ℕ) : Continuous (fun x ↦ error (a x) (p x) (r x) (δ x) q) := by
  induction q with
  | zero => exact hr
  | succ n ih =>
    have h := (continuous_orbit n).comp (ha.prodMk hp)
    exact (((((continuous_const.add (h.fst.norm.pow 2)).add (h.snd.norm.pow 2)).add
      (continuous_const.mul ih)).mul ih).add hδ)

private lemma step_position {a c x z : ℂ} {e δ : ℝ} (hx : ‖x-z‖ ≤ e) (hc : ‖c-a‖ ≤ δ)
    (u : ℂ) : ‖quad c x - quad a z‖ ≤ (2 + ‖z‖^2 + ‖u‖^2 + 2*e)*e + δ := by
  have he := (norm_nonneg _).trans hx
  rw [show quad c x - quad a z = ((x-z) + 2*z)*(x-z) + (c-a) by unfold quad; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  refine add_le_add (mul_le_mul ?_ hx (norm_nonneg _) (by positivity)) hc
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_ofNat]
  nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg ‖u‖]

private lemma step_secant {x y z v u : ℂ} {e δ : ℝ}
    (hx : ‖x-z‖ ≤ e) (hy : ‖y-z‖ ≤ e) (hv : ‖v-u‖ ≤ e) (hδ : 0 ≤ δ) :
    ‖(x+y)*v - 2*z*u‖ ≤ (2 + ‖z‖^2 + ‖u‖^2 + 2*e)*e + δ := by
  have he := (norm_nonneg _).trans hx
  rw [show (x+y)*v - 2*z*u = ((x-z)+(y-z))*v + 2*z*(v-u) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have u1 := mul_le_mul ((norm_add_le _ _).trans (add_le_add hx hy))
    (show ‖v‖ ≤ ‖u‖+e by linarith [norm_sub_norm_le v u]) (norm_nonneg _) (by positivity)
  have u2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * ‖z‖ by positivity)
  nlinarith [mul_nonneg he (sq_nonneg (‖z‖-1)), mul_nonneg he (sq_nonneg (‖u‖-1))]

/-- Valid for the entire dynamical disk and the entire parameter cell. -/
public theorem error_bound {a c p x y : ℂ} {r δ : ℝ} (hc : ‖c-a‖ ≤ δ)
    (hx : ‖x-p‖ ≤ r) (hy : ‖y-p‖ ≤ r) (n : ℕ) :
    ‖(orbit c x n).1 - (orbit a p n).1‖ ≤ error a p r δ n ∧
    ‖(orbit c y n).1 - (orbit a p n).1‖ ≤ error a p r δ n ∧
    ‖secant c x y n - (orbit a p n).2‖ ≤ error a p r δ n := by
  induction n with
  | zero => exact ⟨hx, hy, by simpa [secant, orbit, error] using (norm_nonneg _).trans hx⟩
  | succ n ih =>
    exact ⟨step_position ih.1 hc _, step_position ih.2.1 hc _,
      step_secant ih.1 ih.2.1 ih.2.2 ((norm_nonneg _).trans hc)⟩

/-- Four strict tests. Only squared norms are used. -/
@[expose] public def Passes (a p : ℂ) (r δ : ℝ) (q : ℕ) : Prop :=
  ‖(orbit a p q).2‖^2 < 1/16 ∧ ‖(orbit a p q).1 - p‖^2 < r^2/16 ∧
    error a p r δ q < 1/4 ∧ error a p 0 δ q < r/4

/-- One successful test certifies every parameter within δ of a. -/
public theorem passes_window {a c p : ℂ} {r δ : ℝ} {q : ℕ}
    (hr : 0 < r) (hc : ‖c-a‖ ≤ δ) (h : Passes a p r δ q) : c ∈ window q (1/2) := by
  obtain ⟨hm,hs,he,hd⟩ := h
  have small : ‖(orbit a p q).2‖ < 1/4 := by nlinarith
  have shift : dist ((quad c)^[q] p) p < r/2 := by
    have hs' : ‖(orbit a p q).1 - p‖ < r/4 := by nlinarith
    have e := (error_bound hc (show ‖p-p‖ ≤ 0 by simp) (show ‖p-p‖ ≤ 0 by simp) q).1
    rw [← (state c p q).1, dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (orbit c p q).1 (orbit a p q).1 p]
  have lip (x) (hx : x ∈ closedBall p r) (y) (hy : y ∈ closedBall p r) :
      ‖secant c x y q‖ < 1/2 := by
    rw [mem_closedBall, dist_eq_norm] at hx hy
    have e := (error_bound hc hx hy q).2.2
    linarith [norm_sub_norm_le (secant c x y q) (orbit a p q).2]
  have maps : MapsTo ((quad c)^[q]) (closedBall p r) (closedBall p r) := by
    intro z hz
    rw [mem_closedBall]
    apply (dist_triangle _ ((quad c)^[q] p) _).trans
    rw [distance_eq]
    have b := mul_le_mul (lip z hz p (mem_closedBall_self hr.le)).le
      (mem_closedBall.mp hz) dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  obtain ⟨x,hx,e,_⟩ := contraction_in_disk le_rfl (by norm_num : (0:ℝ)<1/2) (by norm_num)
    hr maps (fun x hx y hy ↦ (lip x hx y hy).le)
  exact ⟨x,e,by rw [← secant_diag]; exact lip x hx x hx⟩

public theorem passes_sound {a c p : ℂ} {r δ : ℝ} {q : ℕ}
    (hr : 0 < r) (hc : ‖c-a‖ ≤ δ) (h : Passes a p r δ q) : c ∈ test q := by
  obtain ⟨x,e,u⟩ := passes_window hr hc h
  exact ⟨x,e,u.trans (by norm_num)⟩

/-- Side length for a dyadic mesh, also used for the trapping radius. -/
@[expose] public def mesh (j : ℕ) : ℝ := (1/2:ℝ)^j

public lemma mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

public lemma mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

public lemma passes_open {X : Type*} [TopologicalSpace X] {a p : X → ℂ} {δ : X → ℝ}
    (ha : Continuous a) (hp : Continuous p) (hδ : Continuous δ) (r : ℝ) (q : ℕ) :
    IsOpen {x | Passes (a x) (p x) r (δ x) q} := by
  have h := (continuous_orbit q).comp (ha.prodMk hp)
  exact (isOpen_lt (h.snd.norm.pow 2) continuous_const).inter
    ((isOpen_lt ((h.fst.sub hp).norm.pow 2) continuous_const).inter
    ((isOpen_lt (continuous_error ha hp continuous_const hδ q) continuous_const).inter
      (isOpen_lt (continuous_error ha hp continuous_const hδ q) continuous_const)))

public lemma small_multiplier {a : ℂ} (ha : a ∈ ⋃ n, test n) :
    ∃ q p, (orbit a p q).1 = p ∧ ‖(orbit a p q).2‖ < 1/4 := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp ha
  obtain ⟨p,hp,hm⟩ := hn
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) hm).eventually_lt_const (by norm_num : (0:ℝ)<1/4)).exists
  have fix := (state a p n).1.symm.trans hp
  have deriv := (state a p n).2.iterate p fix k
  rw [← iterate_mul] at deriv
  refine ⟨n*k,p,?_,?_⟩
  · rw [(state _ _ _).1, iterate_mul, iterate_fixed fix]
  · rw [(state _ _ _).2.unique deriv, norm_pow]
    exact hk

/-- Every attracting parameter admits a certificate using only an
iterate of its own critical value as a trial point. -/
public theorem passes_complete {a : ℂ} (ha : a ∈ ⋃ n, test n) :
    ∃ q m j, Passes a (critical m a) (mesh j) 0 q := by
  obtain ⟨q,p,hp,hm⟩ := small_multiplier ha
  have cont : Continuous (fun r ↦ error a p r 0 q) :=
    continuous_error continuous_const continuous_const continuous_id continuous_const q
  have near := (cont.tendsto 0).comp mesh_tendsto
  rw [error_zero] at near
  obtain ⟨j,hj⟩ := (near.eventually_lt_const (by norm_num : (0:ℝ)<1/4)).exists
  have hr := mesh_pos j
  have pass : Passes a p (mesh j) 0 q := by
    refine ⟨by nlinarith [norm_nonneg (orbit a p q).2], ?_, hj, ?_⟩
    · rw [hp, sub_self, norm_zero]
      nlinarith
    · rw [error_zero]
      positivity
  have nb : {z | Passes a z (mesh j) 0 q} ∈ 𝓝 p :=
    (passes_open continuous_const continuous_id continuous_const (mesh j) q).mem_nhds pass
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp nb
  obtain ⟨m,hit⟩ := critical_approach ((state _ _ _).1.symm.trans hp)
    (state a p q).2 (hm.trans (by norm_num)) hr
  exact ⟨q,m,j,sub (critical_eq m a ▸ hit)⟩

/-- Every sequence of shrinking cells about an attracting parameter
eventually succeeds with a fixed triple of integer witnesses. -/
public theorem eventually_passes {c : ℂ} (hc : c ∈ ⋃ n, test n)
    {a : ℕ → ℂ} {δ : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 c)) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ q m j, ∀ᶠ n in atTop, Passes (a n) (critical m (a n)) (mesh j) (δ n) q := by
  obtain ⟨q,m,j,h⟩ := passes_complete hc
  have op : IsOpen {w : ℂ × ℝ | Passes w.1 (critical m w.1) (mesh j) w.2 q} :=
    passes_open continuous_fst ((critical_entire m).continuous.comp continuous_fst)
      continuous_snd _ _
  exact ⟨q,m,j,(ha.prodMk_nhds hδ).eventually (op.eventually_mem (x := (c,0)) h)⟩

end
end MandelbrotArea.Periods
