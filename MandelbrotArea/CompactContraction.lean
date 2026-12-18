module

public import MandelbrotArea.StrictImage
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

Apply the uniform derivative estimate to a convex compact core. A
surjectively invariant subset of this core has at most one point.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


variable {D K : Set ℂ} {Q : ℂ → ℂ} {R : ℝ}

/-- The image lies in a compact convex core of a bounded open set. -/
public structure Inside (D K : Set ℂ) (Q : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  bd : D ⊆ ball 0 R
  op : IsOpen D
  co : Convex ℝ K
  compact : IsCompact K
  sub : K ⊆ D
  hol : DifferentiableOn ℂ Q D
  maps : MapsTo Q D K

namespace Inside

variable (h : Inside D K Q R)
include h

public lemma self : MapsTo Q D D := h.maps.mono_right h.sub

public lemma strict : StrictImage D K Q R :=
  ⟨h.pos,h.bd,h.op,h.compact,h.sub,h.hol,h.maps⟩

public lemma contracts {a : ℝ} (pa : 0 < a) :
    ∃ n : ℕ, ∀ y ∈ K, ‖deriv (Q^[n]) y‖ < a := h.strict.contracts pa

public theorem subsingleton {X : Set ℂ} (e : X ⊆ D) (s : SurjOn Q X X) :
    X.Subsingleton := by
  have sub : X ⊆ K := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := s hx
    exact h.maps (e hy)
  intro x hx y hy
  by_contra q
  have p : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr q)
  have r := h.pos
  obtain ⟨n,g⟩ := h.contracts (show 0 < ‖x-y‖ / (4*R) by positivity)
  obtain ⟨u,hu,m⟩ := s.iterate n hx
  obtain ⟨v,hv,k⟩ := s.iterate n hy
  have b := h.co.norm_image_sub_le_of_norm_deriv_le
    (fun _ hz ↦ (h.hol.iterate h.self n).differentiableAt (h.op.mem_nhds (h.sub hz)))
    (fun z hz ↦ (g z hz).le) (sub hv) (sub hu)
  rw [m,k] at b
  have w := b.trans (mul_le_mul_of_nonneg_left (h.strict.diam (e hu) (e hv)) (by positivity))
  rw [show ‖x-y‖ / (4*R) * (2*R) = ‖x-y‖ / 2 by field_simp; norm_num] at w
  linarith

public theorem attracts {y : ℂ} (e : y ∈ D) (q : Q y = y) : ‖deriv Q y‖ < 1 := by
  exact h.strict.attracts e q

end Inside

end
end MandelbrotArea.Periods.Renorm
