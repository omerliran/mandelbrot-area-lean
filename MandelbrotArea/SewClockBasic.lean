module

public import MandelbrotArea.DiskWordMain
public import MandelbrotArea.CapJoinReparam
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reparametrization through unmarked seams
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b y z w : ℂ} {K M U V W D : Set ℂ} {C : ℂ → ℂ}
  {γ η ρ ξ ν ι γ₁ η₁ : C(I,ℂ)} {L : ℝ → ℂ} {α β τ : ℝ}

/-- Open times avoid the retained marks. Either endpoint may itself
be a forgotten mark or a retained one. -/
@[expose] public def ClearArc (M : Set ℂ) (γ : C(I,ℂ)) :=
  ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M

public theorem ClearArc.refl (d : ClearArc M γ) : Same M γ γ :=
  JoinedIn.refl ⟨rfl,rfl,d⟩

public theorem ClearArc.join (g : ClearArc M γ) (h : ClearArc M η)
    (p : γ 1 = η 0) (r : γ 1 ∉ M) : ClearArc M (splice γ η p) :=
  splice_avoids g h p r

public theorem ClearArc.back (g : ClearArc M γ) : ClearArc M (backPath γ) :=
  fun t a b => g (unitInterval.symm t) (mt unitInterval.symm_eq_zero.mp b)
    (mt unitInterval.symm_eq_one.mp a)

/-- A change of clock can pause at an endpoint when the resulting
path still avoids the marks at all open times. -/
public theorem ClearArc.reparam (g : ClearArc M γ) (h : ClearArc M η) (r : C(I,I))
    (a : r 0 = 0) (b : r 1 = 1) (e : ∀ t, η t = γ (r t)) : Same M γ η := by
  let T (q : I × I) : I :=
    ⟨AffineMap.lineMap q.2.val (r q.2).val q.1.val,
      (convex_Icc (0:ℝ) 1).lineMap_mem q.2.property (r q.2).property q.1.property⟩
  have c : Continuous T := by
    unfold T
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).lineMap
      (continuous_subtype_val.comp (r.continuous.comp continuous_snd))
      (continuous_subtype_val.comp continuous_fst)) _
  refine same_square (γ ∘ T) (γ.continuous.comp c) ?_ ?_ ?_ ?_ ?_
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T]))
  · intro t
    rw [e]
    exact congrArg γ (Subtype.ext (by simp [T]))
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T,a]))
  · intro t
    exact congrArg γ (Subtype.ext (by simp [T,b]))
  intro q u v
  by_cases w : q.1 = 1
  · have eq : T q = r q.2 := Subtype.ext (by simp [T,w])
    rw [comp_apply,eq,← e]
    exact h _ u v
  have l : 0 < q.2.val := lt_of_le_of_ne q.2.property.1 (unitInterval.coe_ne_zero.mpr u).symm
  have m : q.2.val < 1 := lt_of_le_of_ne q.2.property.2 (unitInterval.coe_ne_one.mpr v)
  have n : q.1.val < 1 := lt_of_le_of_ne q.1.property.2 (unitInterval.coe_ne_one.mpr w)
  have lo : 0 < (T q).val := by
    simp only [T,AffineMap.lineMap_apply_ring]
    nlinarith only [mul_pos (sub_pos.mpr n) l,mul_nonneg q.1.property.1 (r q.2).property.1]
  have hi : (T q).val < 1 := by
    simp only [T,AffineMap.lineMap_apply_ring]
    nlinarith only [mul_pos (sub_pos.mpr n) (sub_pos.mpr m),
      mul_nonneg q.1.property.1 (sub_nonneg.mpr (r q.2).property.2)]
  exact g _ (unitInterval.coe_ne_zero.mp lo.ne') (unitInterval.coe_ne_one.mp hi.ne)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
