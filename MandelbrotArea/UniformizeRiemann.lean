module

public import MandelbrotArea.UniformizeOptimal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Schwarz.Mobius

/-!
# Riemann coordinates on a bounded simply connected domain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Extremal
open Renorm Renorm.Recurrence
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} {L : Filter ι} [NeBot L] {F G : ι → ℂ → ℂ}

/-- Riemann mapping on a bounded simply connected domain, normalized at
a specified point. There is no regularity assumption on the boundary. -/
public theorem riemann (o : IsOpen U) (s : IsSimplyConnected U)
    (h : Bornology.IsBounded U) (i : a ∈ U) :
    ∃ φ : ℂ → ℂ, DiskMap φ U ∧ φ 0 = a := by
  obtain ⟨b,j,k⟩ := ((o.eventually_mem i).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:={a}ᶜ) (a:=a))).exists
  obtain ⟨f,d,m⟩ := optimal o s.isPathConnected.isConnected.isPreconnected h i j
    (show a ≠ b from fun e ↦ k e.symm)
  have p : BijOn f U Renorm.disk := by
    refine ⟨d.into,d.inj,?_⟩
    intro w u
    by_contra v
    obtain ⟨g,l,t⟩ := d.improve o s i j (fun e ↦ k e.symm) u v
    exact (not_lt.mpr (m g l)) t
  refine ⟨invFunOn f U,DiskMap.of_bij ?_ (p.invOn_invFunOn.symm.bijOn
    p.surjOn.mapsTo_invFunOn p.mapsTo),?_⟩
  · intro z y
    obtain ⟨x,l,rfl⟩ := p.surjOn y
    exact inverse_analytic o d.inj l (d.analytic x l)
  rw [← d.center]
  exact d.inj.leftInvOn_invFunOn i

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
