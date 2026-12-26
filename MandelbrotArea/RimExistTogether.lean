module

public import MandelbrotArea.RimExistBasic

/-!
# One physical sheet over an entire open segment
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {m j : ℕ} {x : ℂ} {P : ℂ ≃ₜ ℂ}
  {G : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ} {t : I}

/-- Agreement at one interior time determines the lift throughout the
open interval, without an endpoint condition on the disk path. -/
public theorem PhysicalSheet.along (h : PhysicalSheet S (P ∘ quad x)^[j] G)
    (c : Cycles m x P) (e : S.marks = labels m x)
    (p : ContinuousOn v (Ioo 0 1)) (u : MapsTo v (Ioo 0 1) disk)
    (l : ∀ t ∈ Ioo (0:I) 1, S.proj (v t) = (P ∘ quad x)^[j] (η t))
    (q : t ∈ Ioo (0:I) 1) (k : G (v t) = η t) :
    RimLift S (P ∘ quad x)^[j] G η v := by
  have eq : EqOn η (G ∘ v) (Ioo (0:I) 1) := by
    refine push_unique c j isPreconnected_Ioo η.continuous.continuousOn (h.cont.comp p u)
      (fun s i => (l s i).symm.trans (h.over _ (u i)).symm) ?_ q k.symm
    intro s i
    rw [← e]
    exact h.avoids (u i)
  exact ⟨h,p,u,fun _ i => eq i⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
