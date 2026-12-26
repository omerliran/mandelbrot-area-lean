module

public import KB.HybridPull
public import MandelbrotArea.Quasiconformal
public import Mathlib.Topology.Sets.VietorisTopology
import Compat.AreaImports

/-!
# Countable selection with marked critical orbits

Nearby parameters may have a quadratic-like restriction with a different
source. The mark is the compact closure of the critical orbit sampled
at the return period. The condition that this entire compact set lie in
a fixed buffer is open in the Vietoris topology. No continuity or
measurability of the assignment of marks is needed.
-/

@[expose] public section
open Set Filter Metric Function MeasureTheory TopologicalSpace
open scoped Topology

namespace MandelbrotArea.Periods.Renorm.Transfer
open Quasiconformal

/-- Countable selection on the images of arbitrary marks. -/
theorem null_of_marks {X : Set ℂ} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    (m : X → Y) (h : ∀ x : X, ∃ D : Set Y, IsOpen D ∧ m x ∈ D ∧
      volume (Subtype.val '' (m ⁻¹' D)) = 0) : volume X = 0 := by
  choose D ho hm hz using h
  obtain ⟨T,t,cover⟩ := (HereditarilyLindelofSpace.isLindelof (range m)).elim_countable_subcover
    D ho (by rintro _ ⟨x,rfl⟩; exact mem_iUnion.mpr ⟨x,hm x⟩)
  refine measure_mono_null (t := ⋃ x ∈ T, Subtype.val '' (m ⁻¹' D x)) ?_
    ((measure_biUnion_null_iff t).mpr fun x _ => hz x)
  intro c hc
  let a : X := ⟨c,hc⟩
  obtain ⟨x,i,k⟩ := mem_iUnion₂.mp (cover (mem_range_self a))
  exact mem_iUnion₂.mpr ⟨x,i,a,k,rfl⟩

/-- The sampled critical orbit. -/
def sample (c : ℂ) (n : ℕ) : Set ℂ :=
  closure (range fun j : ℕ => ((quad c)^[n+1])^[j] 0)

variable {n : ℕ} {c : ℂ} {U V : Set ℂ}

theorem sample_subset (q : QuadraticLike ((quad c)^[n+1]) U V)
    (hc : 0 ∈ filled ((quad c)^[n+1]) U) :
    sample c n ⊆ filled ((quad c)^[n+1]) U := by
  refine closure_minimal ?_ q.compact.isClosed
  rintro _ ⟨i,rfl⟩ j
  rw [← iterate_add_apply]
  exact hc (j+i)

theorem sample_compact (h : HasReturn c n) : IsCompact (sample c n) := by
  obtain ⟨U,V,q,hc⟩ := h
  exact q.compact.of_isClosed_subset isClosed_closure (sample_subset q hc)

/-- A chart covers this parameter whenever the entire sampled critical orbit
lies in the buffer. -/
theorem inside {B T : Set ℂ} (h : sample c n ⊆ B) (j : closure B ⊆ T) :
    0 ∈ filled ((quad c)^[n+1]) (B ∩ ((quad c)^[n+1]) ⁻¹' T) := by
  have hb (i : ℕ) : ((quad c)^[n+1])^[i] 0 ∈ B :=
    h (subset_closure (mem_range_self i))
  intro i
  refine ⟨hb i, ?_⟩
  have t := hb (i+1)
  rw [iterate_succ_apply'] at t
  exact j (subset_closure t)

/-- Local nullity on a marked chart suffices even if there is no fixed
parameter neighborhood where all the markings work. -/
theorem maximal_null
    (local_step : ∀ (c : ℂ) (B T : Set ℂ) (r : ℝ),
      0 < r → IsOpen B → IsOpen T → IsCompact (closure B) → closure B ⊆ T →
      (∀ b ∈ ball c r, closure (B ∩ ((quad b)^[n+1]) ⁻¹' T) ⊆ B ∧
        QuadraticLike ((quad b)^[n+1]) (B ∩ ((quad b)^[n+1]) ⁻¹' T) T) →
      volume {b : ℂ | b ∈ ball c r ∧ b ∈ exceptional ∧ MaximalReturn b n ∧
        0 ∈ filled ((quad b)^[n+1]) (B ∩ ((quad b)^[n+1]) ⁻¹' T)} = 0) :
    volume {b : ℂ | b ∈ exceptional ∧ MaximalReturn b n} = 0 := by
  let X := {b : ℂ | b ∈ exceptional ∧ MaximalReturn b n}
  let m : X → ℂ × Compacts ℂ := fun b => (b.val,⟨sample b.val n, sample_compact b.property.2.1⟩)
  apply null_of_marks m
  intro a
  obtain ⟨U,V,q,hc⟩ := a.property.2.1
  obtain ⟨B,T,bo,ot,bk,j,d,ev⟩ := persistent q hc
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ev
  let D := ball a.val r ×ˢ {K : Compacts ℂ | (K : Set ℂ) ⊆ B}
  have ho : IsOpen D := isOpen_ball.prod (Compacts.isOpen_subsets_of_isOpen bo)
  refine ⟨D,ho,⟨mem_ball_self hr,(sample_subset q hc).trans d⟩,
    measure_mono_null ?_ (local_step a.val B T r hr bo ot bk j fun _ hb => h hb)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hx.1,x.property.1,x.property.2,inside hx.2 j⟩

end MandelbrotArea.Periods.Renorm.Transfer
