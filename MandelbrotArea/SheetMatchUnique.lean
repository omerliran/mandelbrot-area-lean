module

public import MandelbrotArea.SheetMatchBasic

/-!
# Uniqueness on a physical sheet and on the initial tip track
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {m j : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ}
  {G R : ℂ → ℂ} {v χ : C(I,ℂ)} {F H : I × I → ℂ}

public theorem PhysicalSheet.unique (c : Cycles m x P) (e : S.marks = labels m x)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (u : z ∈ disk) (h : G z = R z) : EqOn G R disk := by
  refine push_unique c j disk_simple.isPathConnected.isConnected.isPreconnected a.cont b.cont
    (fun t k => (a.over t k).trans (b.over t k).symm) ?_ u h
  intro t k
  rw [← e]
  exact b.avoids k

public theorem PhysicalSheet.track (c : Cycles m x P) (e : S.marks = labels m x)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (h : TipLift S F v H)
    (p : χ 0 = G (v 0)) (q : ∀ t, (P ∘ quad x)^[j] (χ t) = F (t,0)) :
    ∀ t, G (H (t,0)) = χ t := by
  have l : Continuous (fun t : I => H (t,0)) :=
    h.cont.comp (continuous_id'.prodMk continuous_const)
  have k : Continuous (fun t : I => G (H (t,0))) :=
    a.cont.comp_continuous l (fun t => h.inside (t,0))
  have eq : EqOn χ (fun t => G (H (t,0))) univ := by
    refine push_unique c j isPreconnected_univ χ.continuous.continuousOn k.continuousOn
      ?_ ?_ (mem_univ (0:I)) ?_
    · intro t _
      rw [q,a.over _ (h.inside _),h.over]
    · intro t _
      rw [← e]
      exact a.avoids (h.inside (t,0))
    · rw [h.start,p]
  exact fun t => (eq (mem_univ t)).symm

end MandelbrotArea.Periods.Renorm.Coverage.Surface
