module

public import MandelbrotArea.OpenCapBasic
import Mathlib.Topology.Path

/-!
# Splicing paths along a moving common endpoint
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {γ η ρ τ : C(I,ℂ)}

public theorem splice_family {A B : I → C(I,ℂ)}
    (c : Continuous (fun q : I × I => A q.1 q.2)) (d : Continuous (fun q : I × I => B q.1 q.2))
    (e : ∀ u, A u 1 = B u 0) :
    Continuous (fun q : I × I => splice (A q.1) (B q.1) (e q.1) q.2) := by
  let U (u : I) : Path (A u 0) (A u 1) := ⟨A u,rfl,rfl⟩
  let V (u : I) : Path (A u 1) (B u 1) := ⟨B u,(e u).symm,rfl⟩
  exact Path.trans_continuous_family U c V d

public theorem splice_eq {q : γ 1 = η 0} {e : ρ 1 = τ 0} (a : γ = ρ) (b : η = τ) :
    splice γ η q = splice ρ τ e := by
  subst ρ τ
  rfl

end MandelbrotArea.Periods.Renorm.Coverage.Surface
