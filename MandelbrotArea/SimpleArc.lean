module

public import MandelbrotArea.SimpleArcDefs
public import MandelbrotArea.SolidRoots
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A simultaneous logarithm along an exterior arc

Lift the terminal difference on the plane, then lift a homotopy
on the entire punctured product. This gives continuity through
the landing point at all positive times without any assumption
on local connectivity of the compact set.
-/

open Set Filter Function Metric
open scoped Topology Real Classical unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan
noncomputable section

private lemma terminal_log {H : Set ℂ} {w : ℂ}
    (k : IsCompact H) (h : Envelope.solid H ⊆ H) (m : w ∉ H) :
    ∃ u : ℂ → ℂ, Continuous u ∧ ∀ z ∈ H, Complex.exp (u z) = w - z := by
  obtain ⟨r,o,i,j,_⟩ := Envelope.avoid k h (finite_singleton w) (disjoint_singleton_right.mpr m)
  let F : C(ℂ,ℂ) := ⟨fun z ↦ w - r z, continuous_const.sub o⟩
  have n (z : ℂ) : F z ≠ 0 := sub_ne_zero.mpr (fun e ↦ j z (mem_singleton_iff.mpr e.symm))
  obtain ⟨u,⟨_,l⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    F (a₀ := 0) (Complex.exp_log (n 0)) n
  refine ⟨u,u.continuous,fun z hz ↦ ?_⟩
  have e : Complex.exp (u z) = w - r z := congrFun l z
  rwa [i z hz] at e

/-- A joint logarithm of the difference between an exterior arc and all
points of a full compact set, except the pair at which they coincide. -/
public theorem arc_log {H : Set ℂ} {a : ℂ} {γ : ℝ → ℂ}
    (k : IsCompact H) (h : Envelope.solid H ⊆ H)
    (ct : ContinuousOn γ (Icc 0 1)) (start : γ 0 = a)
    (away : ∀ t ∈ Ioc 0 1, γ t ∉ H) :
    ∃ B, ArcLog H a γ B := by
  obtain ⟨u,uc,ue⟩ := terminal_log k h (away 1 ⟨zero_lt_one,le_rfl⟩)
  let time : I × ↥(arcSet H a) → ℝ := fun p ↦ 1 + (p.1:ℝ) * (p.2.val.1 - 1)
  have lower (p : I × ↥(arcSet H a)) : p.2.val.1 ≤ time p := by
    unfold time
    linarith only [mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr p.2.property.1.2)]
  have range_time (p : I × ↥(arcSet H a)) : time p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨p.2.property.1.1.trans (lower p),?_⟩
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.1.property.1
      (sub_nonpos.mpr p.2.property.1.2))
  have nz (p : I × ↥(arcSet H a)) : γ (time p) - p.2.val.2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    rcases (range_time p).1.eq_or_lt with z | z
    · have t0 : p.2.val.1 = 0 := le_antisymm ((lower p).trans z.ge) p.2.property.1.1
      rw [← z,start] at e
      exact p.2.property.2.2.elim (fun v ↦ v t0) (fun v ↦ v e.symm)
    · apply away _ ⟨z,(range_time p).2⟩
      rw [e]
      exact p.2.property.2.1
  have tc : Continuous time := by unfold time; fun_prop
  have sc : Continuous (fun p : I × ↥(arcSet H a) ↦ p.2.val.2) := by fun_prop
  let F : C(I × ↥(arcSet H a),{z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨γ (time p) - p.2.val.2,nz p⟩,
      ((ct.comp_continuous tc range_time).sub sc).subtype_mk _⟩
  let G : C(↥(arcSet H a),ℂ) := ⟨fun p ↦ u p.val.2,uc.comp (by fun_prop)⟩
  have r (p : ↥(arcSet H a)) :
      F (0,p) = (⟨Complex.exp (G p),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change γ (time (0,p)) - p.val.2 = Complex.exp (u p.val.2)
    rw [ue _ p.property.2.1]
    simp [time]
  let L := Complex.isCoveringMap_exp.liftHomotopy F G r
  let R : C(↥(arcSet H a),ℂ) :=
    ⟨fun p ↦ L (1,p),L.continuous.comp (continuous_const.prodMk continuous_id')⟩
  have E (p : ↥(arcSet H a)) : Complex.exp (R p) = γ p.val.1 - p.val.2 := by
    have j : Complex.exp (R p) = γ (time (1,p)) - p.val.2 := congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F G r) (1,p))
    simpa [time] using j
  let B := fun p ↦ if hp : p ∈ arcSet H a then R ⟨p,hp⟩ else 0
  have d : (arcSet H a).domRestrict B = R := by ext p; simp [B]
  refine ⟨B,continuousOn_iff_continuous_domRestrict.mpr (d.symm ▸ R.continuous),?_⟩
  intro p hp
  simpa only [B,dite_eq_left hp] using E ⟨p,hp⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Fan
