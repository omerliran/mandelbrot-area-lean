module

public import MandelbrotArea.PunctureBasic

/-!
# Uniqueness of a disk lift on a preconnected set
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open Visits.Rescaling.Span

variable {U : Set ℂ} {P : ℂ → ℂ}
  {X : Type} [TopologicalSpace X] {S : Set X} {f h : X → ℂ} {v : X}

public theorem LiftsOn.unique {h' : X → ℂ}
    (d : LiftsOn P S f h) (e : LiftsOn P S f h')
    (q : Projection U P) (o : IsOpen U) (k : IsPreconnected S)
    (w : v ∈ S) (i : h v = h' v) : EqOn h h' S := by
  intro z hz
  refine k.induction₂' (fun x y => h x = h' x → h y = h' y) ?_
    (fun _ _ _ _ _ _ a b => b ∘ a) w hz i
  intro x hx
  by_cases a : h x = h' x
  · obtain ⟨V, u, inj⟩ := q.local_inj o (d.into hx)
    have u' : V ∈ 𝓝 (h' x) := by rwa [← a]
    filter_upwards [d.cont x hx u, e.cont x hx u', self_mem_nhdsWithin] with y m n hy
    exact ⟨fun _ => inj m n ((d.proj y hy).trans (e.proj y hy).symm), fun _ => a⟩
  filter_upwards [((d.cont x hx).sub (e.cont x hx)).eventually_ne (sub_ne_zero.mpr a)]
    with y b
  exact ⟨fun r => (a r).elim, fun r => (sub_ne_zero.mp b r).elim⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
