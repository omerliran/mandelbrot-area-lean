module

public import MandelbrotArea.UniformizeDescend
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
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Contractible

/-!
# A topological marking is sufficient for the analytic square coordinate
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

variable {h ψ : ℂ → ℂ}

/-- The domain coordinate need only be a topological change fixing the
origin. The target coordinate need only be a bijection. -/
public theorem change (d : AnalyticOnNhd ℂ f Renorm.disk)
    (m : BijOn g Renorm.disk Renorm.disk) (v : MapsTo h Renorm.disk Renorm.disk)
    (l : ContinuousOn g Renorm.disk) (k : ContinuousOn h Renorm.disk)
    (p : ∀ x ∈ Renorm.disk, g (h x) = x) (z : g 0 = 0)
    (b : BijOn ψ Renorm.disk V) (e : ∀ x ∈ Renorm.disk, f x = ψ (g x ^ 2)) :
    ∃ φ, DiskMap φ V ∧ ∀ x ∈ Renorm.disk, f x = φ (x^2) := by
  let t := fun x ↦ h (-g x)
  have y : MapsTo t Renorm.disk Renorm.disk := fun _ i ↦ v (Charts.neg_mem (m.mapsTo i))
  have u (x) (i : x ∈ Renorm.disk) : g (t x) = -g x := p _ (Charts.neg_mem (m.mapsTo i))
  have a : Pairing f t := by
    refine ⟨d,k.comp l.neg (fun _ i ↦ Charts.neg_mem (m.mapsTo i)),y,?_,?_,?_,?_⟩
    · intro x i
      exact m.injOn (y (y i)) i (by rw [u _ (y i),u _ i,neg_neg])
    · exact m.injOn (y Charts.center_mem) Charts.center_mem
        (by rw [u _ Charts.center_mem,z,neg_zero])
    · intro x i w
      have r := u _ i
      rw [w] at r
      exact m.injOn i Charts.center_mem ((neg_eq_self.mp r.symm).trans z.symm)
    intro x i w j
    rw [e x i,e w j,b.injOn.eq_iff (disk_square (m.mapsTo i)) (disk_square (m.mapsTo j)),
      eq_comm,sq_eq_sq_iff_eq_or_eq_neg,← u x i,m.injOn.eq_iff j i,m.injOn.eq_iff j (y i)]
  apply a.target
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x,i,rfl⟩
    rw [e _ i]
    exact b.mapsTo (disk_square (m.mapsTo i))
  intro x i
  obtain ⟨w,j,rfl⟩ := b.surjOn i
  obtain ⟨y',rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  obtain ⟨t',t₀,t₁⟩ := m.surjOn (disk_unsquare j)
  exact ⟨t',t₀,by rw [e _ t₀,t₁]⟩

end Extremal
end
end MandelbrotArea.Periods.Parapuzzle
