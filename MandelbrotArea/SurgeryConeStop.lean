module

public import MandelbrotArea.SurgeryConeRay
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The first tangent disk with radius seven eighths of the displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cone

open Edge Tangent Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public lemma first_zero {f : ℝ → ℝ} (a : Continuous f) (p : 0 < f 0) (q : 0 ≤ d)
    (h : f d ≤ 0) : ∃ t, 0 < t ∧ t ≤ d ∧ f t = 0 ∧ ∀ s ∈ Icc 0 t, 0 ≤ f s := by
  let S := Icc 0 d ∩ {t | f t = 0}
  have k : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq a continuous_const)
  have y : S.Nonempty := by
    obtain ⟨t,j,e⟩ := intermediate_value_Icc' q a.continuousOn (show 0 ∈ Icc (f d) (f 0) from
      ⟨h,p.le⟩)
    exact ⟨t,j,e⟩
  obtain ⟨t,⟨⟨r,l⟩,e⟩,m⟩ := k.exists_isLeast y
  change f t = 0 at e
  refine ⟨t,lt_of_le_of_ne r (fun b ↦ p.ne ((congrArg f b).trans e).symm),l,e,?_⟩
  intro s u
  by_contra! b
  obtain ⟨x,j,v⟩ := intermediate_value_Icc' u.1 a.continuousOn (show 0 ∈ Icc (f s) (f 0) from
    ⟨b.le,p.le⟩)
  have w := m (show x ∈ S from ⟨⟨j.1,j.2.trans (u.2.trans l)⟩,v⟩)
  exact b.ne ((congrArg f (le_antisymm (u.2.trans w) j.2)).trans v)

public structure Stop (H : ↑components) (z : ℂ) (t : ℝ) : Prop where
  unit : ‖z‖ = 1
  pos : 0 < t
  tangent : insideRadius H z t = 7*t/8
  wide : ∀ s ∈ Icc 0 t, 7*s/8 ≤ insideRadius H z s

public theorem stop (s : c ∉ attracting) (H : ↑components) :
    ∃ z t, Stop H z t ∧ t ≤ dist c (central H).val ∧
      dist c (along H z t) = dist c (central H).val - t := by
  obtain ⟨z,u,e⟩ := direction s H
  let f := fun w : ℝ ↦ insideRadius H z w - 7*w/8
  have a : Continuous f := (radius_continuous H z).sub
    ((continuous_const.mul continuous_id').div_const _)
  have p : 0 < f 0 := by simpa [f,initial] using Edge.pos H
  have q := center_dist_pos s H
  have h : f (dist c (central H).val) ≤ 0 := by
    unfold f
    rw [insideRadius,e,infDist_zero_of_mem (show c ∈ H.valᶜ from outside_component s H)]
    linarith only [q]
  obtain ⟨t,r,l,v,b⟩ := first_zero a p q.le h
  exact ⟨z,t,⟨u,r,sub_eq_zero.mp v,fun w k ↦ sub_nonneg.mp (b w k)⟩,l,by
    simpa only [e] using distance H u l⟩

end Cone

end
end MandelbrotArea.Periods.Surgery
