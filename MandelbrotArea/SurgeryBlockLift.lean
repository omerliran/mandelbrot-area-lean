module

public import MandelbrotArea.SurgeryChartTrap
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
# A one-block inverse in the critical value domain of an actual restriction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}


public lemma value_chart (h : Charts c n S W φ ψ) :
    DiskMap (tailChart c n S ψ) (quad c '' S) := by
  refine DiskMap.of_bij h.tail_analytic ⟨fun _ v ↦ (invFunOn_pos (h.reaches v)).1,
    h.tail_inj,?_⟩
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨z,hz,rfl⟩ := h.source.bij.surjOn m
  exact ⟨_,disk_square hz,h.tail_value hz⟩

public theorem value_coordinates (d : QuadraticLike ((quad c)^[q]) S W) (p : 0 < q) :
    Nonempty (Coordinates (quad c '' S)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,a⟩ := d.charts
  exact coordinates (value_chart a)

public lemma both_roots (d : QuadraticLike ((quad c)^[q]) S W) (p : 0 < q)
    (v : quad c z ∈ quad c '' S) : z ∈ S := by
  obtain ⟨w,m,e⟩ := v
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at e
  rcases e with rfl|rfl
  · exact m
  simpa only [neg_neg] using d.neg_source p m

/-- Over the whole critical value domain, the only value to omit for
one inverse block is the parameter itself. -/
public theorem lift_one (d : QuadraticLike ((quad c)^[q]) S W) (p : 0 < q)
    (a : AnalyticOnNhd ℂ f Renorm.disk) (m : MapsTo f Renorm.disk (quad c '' S))
    (h : c ∉ f '' Renorm.disk) (b : x ∈ quad c '' S) (e : (quad c)^[q] x = f 0) :
    ∃ g, AnalyticOnNhd ℂ g Renorm.disk ∧ MapsTo g Renorm.disk (quad c '' S) ∧
      g 0 = x ∧ ∀ z ∈ Renorm.disk, (quad c)^[q] (g z) = f z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨φ,ψ,k⟩ := d.charts
  rw [iterate_succ_apply'] at e
  have y (i) (l : i < 1) : critical i c ∉ f '' Renorm.disk := by
    rw [show i = 0 by omega]
    exact h
  obtain ⟨r,t,j,u⟩ := ReturnJet.regular_lift a y le_rfl
    (show (quad c)^[1] ((quad c)^[n] x) = f 0 from e)
  let g := invFunOn ((quad c)^[n]) (quad c '' S) ∘ r
  have v (z) (w : z ∈ Renorm.disk) : r z ∈ W := by
    have l : quad c (r z) = f z := u z w
    exact d.inside (subset_closure (both_roots d p (l.symm ▸ m w)))
  have l (z) (w : z ∈ Renorm.disk) :
      g z ∈ quad c '' S ∧ (quad c)^[n] (g z) = r z := by
    obtain ⟨i,k₀,t₀⟩ := k.target.bij.surjOn (v z w)
    apply invFunOn_pos
    rw [← t₀]
    exact k.reaches k₀
  refine ⟨g,fun z w ↦ ?_,fun z w ↦ (l z w).1,?_,fun z w ↦ ?_⟩
  · have r₀ := inverse_analytic k.first_open k.tail_injective (l z w).1
      (iterate_entire c _ _ (mem_univ _))
    exact r₀.comp_of_eq (t z w) (l z w).2.symm
  · exact k.tail_injective (l _ Charts.center_mem).1 b ((l _ Charts.center_mem).2.trans j)
  rw [iterate_succ_apply',(l z w).2]
  exact u z w

end Induced

end
end MandelbrotArea.Periods.Surgery
