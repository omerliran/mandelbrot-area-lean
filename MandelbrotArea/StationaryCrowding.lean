module

public import MandelbrotArea.StationaryBranch
public import MandelbrotArea.StationaryRatios
public import MandelbrotArea.StationaryOverlap
import MandelbrotArea.PhysicalGrowth
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded overlap of the continued nodes

Koebe quarter at the center of the input disk separates each node from
every omitted mark. On the inner sixteenth, growth costs at most half
this separation. A packing estimate counts all participating labels,
and at most two positive depths can have any given label.
-/

open Set Filter Function Metric
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z w : ℂ} {p h m l : ℕ} {r : ℕ → ℝ} {f g : ℂ → ℂ} {C ρ : ℝ}

/-- Control of the central value and derivative of every inverse node,
in the scale of its backward cycle label. -/
@[expose] public def Centered (c z : ℂ) (p h m : ℕ) (r : ℕ → ℝ) (g : ℂ → ℂ)
    (w : ℂ) (C : ℝ) : Prop :=
  ∀ l ≤ m,
    let i := label p h l
    dist (node c m g l w) (point c z i) ≤ C*r i ∧
    r i / C ≤ ‖deriv (node c m g l) w‖ ∧
    ‖deriv (node c m g l) w‖ ≤ C*r i

/-- Every point in an inner node lies near its own mark and stays a
definite distance from every mark, in units of the node's label. -/
public theorem Centered.node_region (t : Centered c z p h m r g w C)
    (hp : 0 < ρ) (hs : ρ ≤ 1) (e : ExactMark c z p) (hk : h < p)
    (u : Inverse c m f g (ball w ρ))
    (a : ∀ v ∈ ball w ρ, ∀ i < p, f v ≠ point c z i) (hl : l ≤ m) :
    node c m g l '' closedBall w (ρ/16) ⊆
      region (2*C) (ρ/(8*C)) (Finset.range p) (point c z) r (label p h l) := by
  rintro _ ⟨v,hv,rfl⟩
  have y := mem_closedBall.mp hv
  have b := Renorm.Visits.physical_growth (u.analytic l) (u.injective hl)
    (show 8*dist v w < ρ by linarith only [y,hp])
  let D := ‖deriv (node c m g l) w‖
  have dn : 0 ≤ D := norm_nonneg _
  have small : dist (node c m g l v) (node c m g l w) ≤ ρ/8*D :=
    b.1.trans (mul_le_mul_of_nonneg_right (by linarith only [y]) dn)
  obtain ⟨near,lo,hi⟩ := t l hl
  constructor
  · apply (dist_triangle _ (node c m g l w) _).trans
    have d := mul_le_mul_of_nonneg_right hs dn
    change D ≤ _ at hi
    linarith only [near,small,hi,d,dn]
  intro i _
  have away : ρ*D/4 ≤ dist (node c m g l w) (point c z i) := by
    by_contra! k
    rw [dist_comm] at k
    obtain ⟨x,hx,q⟩ := koebe_quarter' (u.analytic l) (u.injective hl) (mem_ball.mpr k)
    apply a _ hx ((l+i)%p) (Nat.mod_lt _ (Nat.zero_lt_of_lt hk))
    rw [← u.iterate hl hx,q]
    have per : IsPeriodicPt (quad c) p z := e.1
    unfold point
    rw [← iterate_add_apply,per.iterate_mod_apply]
  calc
    _ = ρ/8*(r (label p h l)/C) := by ring
    _ ≤ ρ/8*D := mul_le_mul_of_nonneg_left lo (by positivity)
    _ ≤ _ := by
      have y := dist_triangle_left (node c m g l w) (point c z i) (node c m g l v)
      linarith only [y,away,small]

/-- A common bound on all positive depths through two periods. Only the
input radius and the control constant at the center enter the bound. -/
public theorem crowding (hc : 1 ≤ C) (hp : 0 < ρ) (hs : ρ ≤ 1) :
    ∃ N : ℕ, ∀ {c z : ℂ} {p h m : ℕ} {r : ℕ → ℝ} {f g : ℂ → ℂ} {w : ℂ},
      ExactMark c z p → Frame c z p r → h < p → m ≤ 2*p →
      Inverse c m f g (ball w ρ) →
      (∀ v ∈ ball w ρ, ∀ i < p, f v ≠ point c z i) →
      Centered c z p h m r g w C →
      Multiplicity c m g (closedBall w (ρ/16)) N := by
  have q := zero_lt_one.trans_le hc
  obtain ⟨N,cap⟩ := overlap (C:=2*C) (c:=ρ/(8*C)) (by linarith only [hc]) (by positivity)
  refine ⟨2*N,?_⟩
  intro c z p h m r f g w e fr hk hm u a t y
  refine cap.nodes (X:=Finset.range p) (b:=point c z) (r:=r)
    (S:=Finset.range m) (label:=fun j ↦ label p h (j+1))
    (V:=fun j ↦ node c m g (j+1) '' closedBall w (ρ/16))
    (fun i hi ↦ (fr i (Finset.mem_range.mp hi)).1)
    (fun i hi j hj ↦ (fr i (Finset.mem_range.mp hi)).2.1 j (Finset.mem_range.mp hj))
    (fun j _ ↦ Finset.mem_range.mpr (label_lt (Nat.zero_lt_of_lt hk) _ _))
    ?_ ?_ y
  · intro i _
    rw [Finset.filter_congr_decidable _ (fun j ↦ label p h (j+1) = i) _]
    exact label_count hk hm i
  exact fun j hj ↦ t.node_region hp hs e hk u a (Finset.mem_range.mp hj)

end
end MandelbrotArea.Periods.Stationary
