module

public import MandelbrotArea.RowCoverage
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Near minimizers of distance to the boundary

Every sufficiently high period has a center whose nearest
boundary point lies in any given boundary neighborhood. Enlarging
each inradius by an arbitrary positive amount gives open sets.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.BoundaryCoverage
noncomputable section


open CenterCount (plentiful center_iff)
open ReturnRatio ReturnJet

public abbrev Edge := ↥(frontier M)

@[expose] public def close (b : ↑centers) (d : ℝ) : Set Edge :=
  {x | dist x.val b.val < (1+d) * inradius b}

public lemma open_close (b : ↑centers) (d : ℝ) : IsOpen (close b d) :=
  isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

public lemma minimum (b : ↑centers) (x : Edge) : inradius b ≤ dist x.val b.val := by
  rw [dist_comm]
  exact disk_le b ball_infDist_compl_subset
    (fun h ↦ (frontier_subset x.property).2 (connectedComponentIn_subset _ _ h))

public theorem near (b : ↑centers) {d : ℝ} (p : 0 < d) (x : Edge) :
    ∃ y ∈ close b d, dist x y ≤ 2*dist x.val b.val := by
  obtain ⟨z,u,e⟩ := nearest b
  refine ⟨⟨z,u⟩,?_,?_⟩
  · change dist z b.val < _
    rw [dist_comm,← e]
    exact lt_mul_of_one_lt_left (inradius_pos b) (by linarith)
  · change dist x.val z ≤ _
    exact (dist_triangle _ b.val _).trans (by rw [← e]; linarith [minimum b x])

@[expose] public def visits (d : ℕ → ℝ) (n : ℕ) : Set Edge :=
  {x | ∃ b : ↑centers, index b = n ∧ x ∈ close b (d n)}

public lemma open_visits (d : ℕ → ℝ) (n : ℕ) : IsOpen (visits d n) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨b,v,h⟩
  exact mem_of_superset ((open_close _ _).mem_nhds h) fun _ u ↦ ⟨b,v,u⟩

public theorem eventual_hits {d : ℕ → ℝ} (p : ∀ n, 0 < d n) {r : ℝ} (y : 0 < r) :
    ∀ᶠ n in atTop, ∀ x : Edge, ∃ z ∈ visits d n, dist x z < r := by
  filter_upwards [plentiful (half_pos y)] with n u x
  obtain ⟨a,j,k⟩ := u 0 _ x.property
  obtain ⟨b,rfl,v⟩ := center_iff.mp k
  obtain ⟨z,l,m⟩ := near b (p n) x
  rw [mem_ball,dist_comm] at j
  exact ⟨z,⟨b,v,l⟩,by linarith⟩

public lemma score_near {d : ℝ} {x : Edge} {b : ↑centers} (p : 0 < d)
    (h : x ∈ close b d) :
    score x.val (componentOf b) < (1+d)^2 := by
  have t := mul_lt_mul_of_pos_right (show dist x.val b.val < _ from h) (scale_pos b)
  rw [mul_assoc] at t
  rw [score_eq]
  exact pow_lt_pow_left₀ (t.trans_le (mul_le_of_le_one_right (by positivity) (inradius_upper b)))
    (mul_nonneg dist_nonneg (scale_pos b).le) (by decide)

end
end MandelbrotArea.Periods.BoundaryCoverage
