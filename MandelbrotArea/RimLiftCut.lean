module

public import MandelbrotArea.RimLiftBasic

/-!
# Interior cuts of a segment lifted on the open interval
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {r : ℝ}
  {G Q : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ} {t₀ t₁ : I}

/-- Choose both cuts strictly inside their respective low tails. -/
public theorem low_times (h : LowStart X v) (k : LowFinish Y v) (p : 0 < r)
    (a : t₀ ∈ Ioo (0:I) 1) (b : t₁ ∈ Ioo (0:I) 1) :
    ∃ u w : I, u ∈ Ioo 0 t₀ ∧ w ∈ Ioo t₁ 1 ∧
      MapsTo v (Ioc 0 u) (X.lowBand r) ∧ MapsTo v (Ico w 1) (Y.lowBand r) := by
  obtain ⟨s,l,d⟩ := h r p
  obtain ⟨t,g,e⟩ := k r p
  obtain ⟨u,u₀,u₁⟩ := exists_between (lt_min a.1 l)
  obtain ⟨w,w₀,w₁⟩ := exists_between (max_lt b.2 g)
  obtain ⟨i,j⟩ := lt_min_iff.mp u₁
  obtain ⟨m,n⟩ := max_lt_iff.mp w₀
  exact ⟨u,w,⟨u₀,i⟩,⟨m,w₁⟩,fun _ z => d ⟨z.1,z.2.trans_lt j⟩,
    fun _ z => e ⟨n.trans_le z.1,z.2⟩⟩

public theorem RimLift.part (h : RimLift S Q G η v) (p : t₀ ∈ Ioo (0:I) 1)
    (q : t₁ ∈ Ioo (0:I) 1) (l : v t₀ ∈ X.lowBand r) (k : v t₁ ∈ Y.lowBand r) :
    ∃ f : C(I,ℂ), LowTips X Y r f ∧ ∀ t : I, η (timePart t₀ t₁ t) = G (f t) := by
  let f : C(I,ℂ) := ⟨v ∘ timePart t₀ t₁,
    h.cont.comp_continuous (timePart t₀ t₁).continuous (timePart_mid p q)⟩
  refine ⟨f,⟨?_,?_,fun t => h.inside (timePart_mid p q t)⟩,
    fun t => h.along _ (timePart_mid p q t)⟩
  · change v (timePart t₀ t₁ 0) ∈ X.lowBand r
    rwa [(timePart t₀ t₁).source]
  · change v (timePart t₀ t₁ 1) ∈ Y.lowBand r
    rwa [(timePart t₀ t₁).target]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
