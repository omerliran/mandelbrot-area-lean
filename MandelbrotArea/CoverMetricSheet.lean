module

public import MandelbrotArea.CoverMetricBasic

/-!
# Analytic inverse charts for the covering density
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U V : Set ℂ} {z : ℂ} {P v : ℂ → ℂ}

public theorem Projection.local_section (p₀ : Projection U P) (o : IsOpen U) (i : z ∈ U) :
    ∃ V v, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ Branch P V v := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o z i
  have m : z ∈ ball z r := mem_ball_self pos
  have := (convex_ball z r).contractibleSpace ⟨_,m⟩
  obtain ⟨j,e⟩ := p₀.sheet i
  obtain ⟨v,b,_⟩ := p₀.sections isOpen_ball (by unfold IsSimplyConnected; infer_instance)
    sub j (by rw [e]; exact m)
  exact ⟨_,v,isOpen_ball,m,sub,b⟩

public theorem Branch.deriv_eq (b₀ : Branch P V v) (p₀ : Projection U P) (o : IsOpen V)
    (i : z ∈ V) : deriv P (v z) * deriv v z = 1 := by
  have eq : P ∘ v =ᶠ[𝓝 z] id := by
    filter_upwards [o.mem_nhds i] with y j using b₀.right y j
  rw [← deriv_comp z (p₀.analytic _ (b₀.into i)).differentiableAt
    (b₀.analytic _ i).differentiableAt,eq.deriv_eq,deriv_id]

public theorem Branch.reg (b₀ : Branch P V v) (p₀ : Projection U P) (o : IsOpen V)
    (i : z ∈ V) : deriv v z ≠ 0 := by
  have e := b₀.deriv_eq p₀ o i
  exact (mul_ne_zero_iff.mp (e.trans_ne one_ne_zero)).2

end MandelbrotArea.Periods.Renorm.Coverage.Surface
