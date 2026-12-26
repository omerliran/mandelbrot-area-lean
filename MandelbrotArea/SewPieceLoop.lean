module

public import MandelbrotArea.SewPieceBasic

/-!
# Contracting a loop inside an unmarked chart disk
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {a : ℂ} {C : ℂ → ℂ} {K U : Set ℂ} {γ : C(I,ℂ)}

public theorem disk_loop_contract (d : DiskMap C U) (n : Disjoint U K)
    (h : ∀ t, γ t ∈ U) (a₀ : γ 0 = a) (a₁ : γ 1 = a) :
    Same K γ (ContinuousMap.const I a) := by
  let u : C(I,ℂ) := ⟨invFunOn C disk ∘ γ,
    d.inverse.continuousOn.comp_continuous γ.continuous h⟩
  have m (t : I) : u t ∈ disk := (invFunOn_pos (d.bij.surjOn (h t))).1
  have b (t : I) : C (u t) = γ t := d.bij.invOn_invFunOn.2 (h t)
  have eq : u 1 = u 0 := d.bij.injOn (m 1) (m 0) (by rw [b,b,a₀,a₁])
  let T (z : I × I) := AffineMap.lineMap (u z.2) (u 0) z.1.val
  have ct : Continuous T := (u.continuous.comp continuous_snd).lineMap
    continuous_const (continuous_subtype_val.comp continuous_fst)
  have into (z : I × I) : T z ∈ disk :=
    (convex_ball (0 : ℂ) 1).lineMap_mem (m z.2) (m 0) z.1.property
  refine same_square (C ∘ T) (d.analytic.continuousOn.comp_continuous ct into)
    ?_ ?_ ?_ ?_ (fun z _ _ ↦ disjoint_left.mp n (d.bij.mapsTo (into z)))
  · intro t
    simp [T,b]
  · intro t
    simp [T,b,a₀]
  · intro t
    simp [T,b]
  · intro t
    simp [T,eq,b,a₀,a₁]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
