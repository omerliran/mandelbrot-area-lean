module

public import MandelbrotArea.SimpleNesting
public import MandelbrotArea.SimpleShrink
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The period realized by nested target disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- A finite chain of disk constraints, with the deepest component
strictly inside the first disk, gives a genuine degree-two restriction.
No controlled radius or modulus is required for this step. -/
public theorem window_level (dp : 1 < d) (e : Cycle c d E) (s : Saturated c d E K)
    (k : IsCompact (closure W)) (avoid : ∀ i, 0 < i → i < d → Disjoint W (E i))
    (np : 0 < N) (chain : ∀ j, j+1 < N → closure (D j) ⊆ D (j+1))
    (disks : ∀ j < N, D j ⊆ W ∧ K ⊆ D j ∧ ∃ φ, DiskMap φ (D j))
    (last : closure (connectedComponentIn ((((quad c)^[d])^[N]) ⁻¹' D (N-1)) 0) ⊆ D 0) :
    ∃ U V, Level c d U V ∧ K ⊆ filled ((quad c)^[d]) U ∧ U ⊆ W := by
  let g := (quad c)^[d]
  let V := window g D N
  let U := connectedComponentIn (g ⁻¹' V) 0
  have z := s.contains e.critical
  have kv : K ⊆ V := in_window s.connected.2 z s.forward
    (fun j l ↦ (disks j l).2.1)
  have ku : K ⊆ U := s.connected.2.subset_connectedComponentIn z
    (s.forward.mono_right kv).subset_preimage
  have v : V ⊆ W := (window_step 0 np (g:=g) (D:=D)).subset_preimage.trans
    (disks 0 np).1
  have b := k.isBounded.subset ((disks 0 np).1.trans subset_closure)
  have mark : g 0 ∈ V := kv (s.forward z)
  obtain ⟨ψ,t,y⟩ := window_chart np b (fun j a ↦ (disks j a).2.2) mark
  have ms (i) (p : 0 < i) (l : i < d) : (quad c)^[i] 0 ∉ V := by
    have x := e.critical_at i
    rw [Nat.mod_eq_of_lt l] at x
    exact fun a ↦ disjoint_left.mp (avoid i p l) (v a) x
  have h := lift e.pos t y ms
  have nest : closure U ⊆ V := window_nesting (cont_point c d) np mark chain last
  have cp := k.of_isClosed_subset isClosed_closure (nest.trans (v.trans subset_closure))
  have deg : QuadraticLike g U V :=
    ⟨h.open_source,h.open_target,cp,nest,(iterate_entire c d).mono (subset_univ _),
      h.maps,h.proper,h.degree_two⟩
  have fill : K ⊆ filled g U := fun x a n ↦ ku (s.forward.iterate n a)
  exact ⟨U,V,Envelope.level dp deg (fill z),fill,subset_closure.trans (nest.trans v)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
