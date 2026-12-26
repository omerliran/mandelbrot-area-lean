module

public import MandelbrotArea.RailLiftBasic

/-!
# Recovering a connected trace from one common lifted point
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {K U Y : Set ℂ} {P F G H : ℂ → ℂ} {n : ℕ} {z x : ℂ}

public theorem Recovered.extend (d : Recovered x n P Y G F)
    (q : Projection U P) (m : Disjoint U (rawPost x n))
    (l : LiftsOn P K (quad x)^[n] H) (t : IsPreconnected K)
    (s : z ∈ Y) (i : z ∈ K) (e : H z = G z) :
    Recovered x n P K H F := by
  have r : EqOn id (F ∘ H) K :=
    raw_unique (x := x) n t continuousOn_id
      (d.sheet.analytic.continuousOn.comp l.cont l.into)
      (fun _ h => ((d.sheet.over _ (l.into h)).trans (l.proj _ h)).symm)
      (fun _ h => d.sheet.clear q m (l.into h)) i
      ((congrArg F e).trans (d.left s)).symm
  exact ⟨l,d.sheet,fun _ h => (r h).symm⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
