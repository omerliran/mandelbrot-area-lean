module

public import MandelbrotArea.PunctureBasic

/-!
# Analyticity and regularity of continuous lifts on open sets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open Visits.Rescaling.Span

variable {x : ℂ} {K U : Set ℂ} {P G g : ℂ → ℂ}

public theorem LiftsOn.analytic (d : LiftsOn P K g G)
    (q : Projection U P) (o : IsOpen U) (j : IsOpen K)
    (a : AnalyticOnNhd ℂ g K) : AnalyticOnNhd ℂ G K := by
  intro z l
  exact q.through o (d.into l) (d.cont.continuousAt (j.mem_nhds l))
    ((a z l).congr ((j.eventually_mem l).mono fun _ w => (d.proj _ w).symm))

public theorem LiftsOn.deriv_ne (d : LiftsOn P K g G)
    (q : Projection U P) (o : IsOpen U) (j : IsOpen K)
    (a : AnalyticOnNhd ℂ g K) (w : x ∈ K) (r : deriv g x ≠ 0) :
    deriv G x ≠ 0 := by
  have e : g =ᶠ[𝓝 x] P ∘ G := (j.eventually_mem w).mono fun _ i => (d.proj _ i).symm
  intro h
  apply r
  rw [e.deriv_eq, deriv_comp x (q.analytic _ (d.into w)).differentiableAt
    (d.analytic q o j a _ w).differentiableAt, h, mul_zero]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
