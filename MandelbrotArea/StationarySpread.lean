module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Propagation of eventual estimates

A bound at any one point extends to an entire neighboring ball.
Connectedness propagates the pointwise bounds and compactness then
provides a single constant and a single eventual estimate.
-/

open Set Filter Metric
open scoped Topology

namespace MandelbrotArea.Periods.Stationary

/-- Propagate a one-point estimate along a connected domain. Neither
continuity of the functions nor a common radius on the domain is needed. -/
public theorem spread {ι : Type} {l : Filter ι} {V : Set ℂ} {f : ι → ℂ → ℝ}
    {d : ι → ℝ} {a : ℂ} (op : IsOpen V) (con : IsPreconnected V)
    (dp : ∀ i, 0 < d i) (mem : a ∈ V) (base : ∀ᶠ i in l, f i a ≤ d i)
    (step : ∀ x ∈ V, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ᶠ i in l, ∀ y ∈ ball x r, ∀ z ∈ ball y r, f i z ≤ C * (d i + f i y))
    (K : Set ℂ) (c : IsCompact K) (sub : K ⊆ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ z ∈ K, f i z ≤ C * d i := by
  let Good (x : ℂ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, f i x ≤ C * d i
  let Bound (S : Set ℂ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ z ∈ S, f i z ≤ C * d i
  have grow (x : ℂ) (hx : x ∈ V) :
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, Good y → Bound (ball y r) := by
    obtain ⟨r,C,rp,cp,h⟩ := step x hx
    refine ⟨r,rp,?_⟩
    rintro y hy ⟨B,bp,e⟩
    refine ⟨C * (1 + B),mul_pos cp (add_pos one_pos bp),?_⟩
    filter_upwards [h,e] with i hi ei z hz
    refine (hi y hy z hz).trans ?_
    rw [mul_assoc,add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ei) cp.le
  have point {S : Set ℂ} (h : Bound S) {z : ℂ} (hz : z ∈ S) : Good z := by
    obtain ⟨C,p,e⟩ := h
    exact ⟨C,p,e.mono fun _ hi ↦ hi z hz⟩
  have start : Good a := ⟨1,one_pos,by simpa using base⟩
  have valid (z : ℂ) (hz : z ∈ V) : Good z := by
    refine con.induction₂' (fun x y ↦ Good x → Good y) ?_
      (fun _ _ _ _ _ _ h k ↦ k ∘ h) mem hz start
    intro x hx
    obtain ⟨r,rp,h⟩ := grow x hx
    rw [op.nhdsWithin_eq hx]
    filter_upwards [ball_mem_nhds x rp] with y hy
    exact ⟨fun gx ↦ point (h x (mem_ball_self rp) gx) hy,
      fun gy ↦ point (h y hy gy) (by rw [mem_ball,dist_comm]; exact mem_ball.mp hy)⟩
  refine c.induction_on (p := Bound) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ m ↦ m.elim⟩
  · rintro S T h ⟨C,p,e⟩
    exact ⟨C,p,e.mono fun _ hi z hz ↦ hi z (h hz)⟩
  · rintro S T ⟨C,cp,e⟩ ⟨B,_,v⟩
    refine ⟨max C B,lt_max_of_lt_left cp,?_⟩
    filter_upwards [e,v] with i h k z hz
    rcases hz with m | m
    · exact (h z m).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (dp i).le)
    exact (k z m).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (dp i).le)
  intro x hx
  obtain ⟨r,rp,h⟩ := grow x (sub hx)
  exact ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x rp),
    h x (mem_ball_self rp) (valid x (sub hx))⟩

end MandelbrotArea.Periods.Stationary
