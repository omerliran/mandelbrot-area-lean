module

public import MandelbrotArea.SurgeryClopen
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The obstruction from a logarithm on the projected continuum
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
namespace Fan

variable {g χ M H : ℂ → ℂ} {S C U V : Set ℂ} {a z w l L : ℂ} {r k n N : ℕ}

/-- Every neighborhood of a point in a nontrivial compact continuum
contains a nontrivial subcontinuum through that point. -/
public lemma small_continuum (k : IsCompact S) (p : IsPreconnected S)
    (m : a ∈ S) (n : ∃ z ∈ S, z ≠ a) (v : U ∈ 𝓝 a) :
    ∃ V, IsPreconnected V ∧ a ∈ V ∧ V ⊆ S ∩ U ∧ ∃ z ∈ V, z ≠ a := by
  obtain ⟨x,w,h⟩ := n
  obtain ⟨r,rp,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp v
  have b := (isCompact_closedBall a r).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨V,_,q,y,e,i,z,j,t⟩ := Surgery.Terminal.lift isOpen_ball b
    (mem_ball_self rp) k.isClosed p (show id a ∈ S from m) w continuous_id IsOpenMap.id
  refine ⟨V,q,y,fun u l ↦ ⟨i l,s (closure_ball_subset_closedBall (e l))⟩,z,j,?_⟩
  rcases t with d|d
  · exact (show z = x from d).trans_ne h
  rintro rfl
  have b := mem_sphere.mp (frontier_ball_subset_sphere d)
  exact rp.ne (by simpa only [dist_self] using b)

/-- A continuous logarithm on the compact projection of a punctured
continuum would give a continuous function with countable range,
vanishing at the puncture and nowhere else. -/
public theorem collapse {b : ℂ} (bn : b ≠ 0) (p : IsPreconnected S) (m : a ∈ S)
    (n : ∃ z ∈ S, z ≠ a) (u : ContinuousOn χ S) (o : χ a = 0)
    (d : ContinuousOn M (S \ {a})) (e : ∀ z ∈ S \ {a}, Complex.exp (M z) = -χ z)
    (k : IsCompact C) (x : MapsTo (fun z ↦ Complex.exp (b * M z)) (S \ {a}) C)
    (h : ContinuousOn H C) (j : ∀ w ∈ C, Complex.exp (H w) = w) : False := by
  let P := fun z ↦ Complex.exp (b * M z)
  let G := fun w ↦ Complex.exp (-H w / b)
  let F := fun z ↦ -χ z * G (P z)
  have hc : ContinuousOn G C := (h.neg.div_const b).cexp
  have fo : F a = 0 := by simp [F,o]
  have f : ContinuousOn F S := by
    have v : ContinuousOn P (S \ {a}) := (continuousOn_const.fun_mul d).cexp
    have t : ContinuousOn F (S \ {a}) :=
      (u.neg.mono sdiff_subset).fun_mul (hc.comp v x)
    intro z w
    by_cases y : z = a
    · subst z
      obtain ⟨R,r⟩ := k.exists_bound_of_continuousOn hc
      have l := u.neg a m
      change Tendsto (fun z ↦ -χ z) (𝓝[S] a) (𝓝 (-χ a)) at l
      rw [o,neg_zero] at l
      unfold ContinuousWithinAt
      rw [fo]
      apply l.zero_mul_isBoundedUnder_le (g:=fun z ↦ G (P z))
      apply isBoundedUnder_of_eventually_le (a:=max R ‖G (P a)‖)
      filter_upwards [self_mem_nhdsWithin] with z w
      by_cases q : z = a
      · subst z; exact le_max_right _ _
      exact (r _ (x ⟨w,q⟩)).trans (le_max_left _ _)
    exact (t z ⟨w,y⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds y)))
  let A := fun i : ℤ ↦ Complex.exp ((i:ℂ) * (2 * (π:ℂ) * Complex.I) / b)
  have value (z) (w : z ∈ S \ {a}) : F z ∈ range A := by
    obtain ⟨i,t⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (show Complex.exp (b * M z) = Complex.exp (H (P z)) from (j _ (x w)).symm)
    refine ⟨i,?_⟩
    unfold F G A
    rw [← e z w,← Complex.exp_add]
    congr 1
    field_simp
    linear_combination -t
  have ct : (F '' S).Countable := by
    refine ((countable_range A).insert 0).mono ?_
    rintro _ ⟨z,w,rfl⟩
    by_cases y : z = a
    · subst z; exact Or.inl fo
    exact Or.inr (value z ⟨w,y⟩)
  obtain ⟨z,w,y⟩ := n
  obtain ⟨i,t⟩ := value z ⟨w,y⟩
  have nz : F z ≠ 0 := t ▸ Complex.exp_ne_zero _
  have bnd := p.intermediate_value m w f.norm
  rw [fo,norm_zero] at bnd
  have count : ((fun z ↦ ‖F z‖) '' S).Countable := by
    exact (ct.image (fun z ↦ ‖z‖)).mono (by rintro _ ⟨v,b,rfl⟩; exact ⟨_,⟨v,b,rfl⟩,rfl⟩)
  have null := (count.mono bnd).measure_zero volume
  rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_eq_zero] at null
  exact (norm_pos_iff.mpr nz).not_ge null

end Fan

end
end MandelbrotArea.Periods.Renorm.Coverage
