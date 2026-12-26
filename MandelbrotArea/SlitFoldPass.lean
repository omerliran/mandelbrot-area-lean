module

public import MandelbrotArea.SlitFoldBasic
import MandelbrotArea.PrimaryLiftSame

/-!
# Passing a marked path through a single slit deformation
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M S : Set ℂ} {γ η : C(I,ℂ)} {D₁ : C(ℂ,ℂ)}

/-- Postcomposition preserves the marked homotopy when unmarked points
stay unmarked. The endpoints of the two paths move together. -/
public theorem Same.post (e : Same M γ η) (d : C(ℂ,ℂ)) (k : MapsTo d Mᶜ Mᶜ) :
    Same M (d.comp γ) (d.comp η) := by
  obtain ⟨F,c,l,r,a,b,v⟩ := e.square
  exact same_square (d ∘ F) (d.continuous.comp c)
    (fun u => congrArg d (l u)) (fun u => congrArg d (r u))
    (fun u => congrArg d (a u)) (fun u => congrArg d (b u))
    (fun z p q => k (v z p q))

/-- Apply the slit homotopy only to an avoiding representative. The
original path is related to it before and after postcomposition. -/
public theorem Sweeps.preserve {O : Set ℂ} (s : Sweeps M S O D₁)
    (n : Disjoint M S) (h : Horizontal M γ) (w : Skips M S γ) :
    Same M γ (D₁.comp γ) := by
  obtain ⟨η,e,b⟩ := w
  have a := e.horizontal h
  have off (t : I) : η t ∉ S := by
    by_cases p : t = 0
    · subst t
      exact disjoint_left.mp n a.1
    by_cases q : t = 1
    · subst t
      exact disjoint_left.mp n a.2.1
    exact b t p q
  refine e.trans (Same.trans ?_ (e.post D₁ s.keep).symm)
  obtain ⟨H,c,l,r,fix,avoid,_⟩ := s.move
  let A (z : I × I) := (z.1,η z.2)
  have t : Continuous A := continuous_fst.prodMk (η.continuous.comp continuous_snd)
  have v : MapsTo A univ (univ ×ˢ Sᶜ) := fun _ _ => ⟨mem_univ _,off _⟩
  exact same_square (H ∘ A) (continuousOn_univ.mp (c.comp t.continuousOn v))
    (fun u => l _ (off u)) (fun u => r _ (off u))
    (fun u => fix u _ a.1) (fun u => fix u _ a.2.1)
    (fun z p q => (avoid z.1 _ (e.right.2.2 z.2 p q) (off z.2)).1)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
