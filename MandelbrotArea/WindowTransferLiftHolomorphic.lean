module

public import MandelbrotArea.WindowTransferLiftPaths
import MandelbrotArea.UniformizeLift
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp

/-!
# Descent from paths to a holomorphic family

The value at time one of each lift is constant along a homotopy with
fixed parameter. Local continuous representatives thus suffice to
obtain a continuous family of endpoints on the entire window.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

namespace Carry

variable {m : ℕ} {D : Set ℂ}

/-- The endpoint functions on the parameter window are analytic and
keep every marked value fixed at each center. -/
public theorem holomorphic (t : Carry m D) (o : IsOpen D) (v : ∀ x ∈ D, Marked m x) :
    ∃ H : ℕ → ℕ → ℂ → ℂ, (∀ j i, i ≤ m → AnalyticOnNhd ℂ (H j i) D) ∧
      (∀ j x, x ∈ D → H j m x = 0) ∧
      (∀ j i, i < m → ∀ x ∈ D, H (j+1) i x ^ 2 = H j (i+1) x - H j 0 x) ∧
      ∀ x ∈ D, critical m x = 0 → ∀ j i, i ≤ m → H j i x = critical i x := by
  obtain ⟨γ,valid,center,loc⟩ := t
  let Y : Set (ℂ × C(I,ℂ)) := {z | z.1 ∈ D ∧ z.2 ∈ centralPaths m z.1}
  obtain ⟨F,cf,init,last,nz,sq,fixed⟩ := endpoints
    (x:=fun z : ↥Y ↦ z.val.1) (γ:=fun z : ↥Y ↦ z.val.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
    (fun z ↦ v _ z.property.1) (fun z ↦ z.property.2)
  have same (x : ℂ) (hx : x ∈ D) {f g : C(I,ℂ)}
      (h : JoinedIn (centralPaths m x) f g) (j i : ℕ) (hi : i ≤ m) :
      F j i ⟨(x,f),hx,h.source_mem⟩ = F j i ⟨(x,g),hx,h.target_mem⟩ := by
    obtain ⟨p,k⟩ := h
    let u (t : I) : ↥Y := ⟨(x,p t),hx,k t⟩
    have uc : Continuous u := (continuous_const.prodMk p.continuous).subtype_mk _
    have eq (j i : ℕ) (hi : i ≤ m) (s t : I) : F j i (u s) = F j i (u t) := by
      induction j generalizing i s t with
      | zero =>
        rcases hi.lt_or_eq with b|rfl
        · rw [init i b,init i b]
        rw [last,last]
      | succ j ih =>
        rcases hi.lt_or_eq with b|rfl
        · refine square_constant ((cf (j+1) i).comp uc) (fun t ↦ nz _ i b _) ?_ s t
          intro y z
          simp only [comp_apply,sq j i b,ih (i+1) b y z,ih 0 (Nat.zero_le _) y z]
        rw [last,last]
    have a : u 0 = (⟨(x,f),hx,by simpa using k 0⟩ : ↥Y) := Subtype.ext (Prod.ext rfl p.source)
    have b : u 1 = (⟨(x,g),hx,by simpa using k 1⟩ : ↥Y) := Subtype.ext (Prod.ext rfl p.target)
    simpa only [a,b] using eq j i hi 0 1
  let H (j i : ℕ) (x : ℂ) :=
    if hx : x ∈ D then F j i ⟨(x,γ x),hx,valid x hx⟩ else 0
  have valH (j i : ℕ) (x : ℂ) (hx : x ∈ D) : H j i x = F j i ⟨(x,γ x),hx,valid x hx⟩ :=
    dite_eq_left hx
  have ct (j i : ℕ) (hi : i ≤ m) : ContinuousOn (H j i) D := by
    intro x hx
    obtain ⟨U,hU,sub,θ,cθ,rep⟩ := loc x hx
    have k : ContinuousOn (H j i) U := by
      let g (y : ↥U) : ↥Y := ⟨(y.val,θ y.val),sub y.property,(rep _ y.property).target_mem⟩
      have cg : Continuous g := (continuous_subtype_val.prodMk cθ.domRestrict).subtype_mk _
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((cf j i).comp cg).congr fun y ↦ ?_
      exact ((same y.val (sub y.property) (rep _ y.property) j i hi).symm.trans
        (valH j i y.val (sub y.property)).symm)
    exact (k x (mem_of_mem_nhdsWithin hx hU)).mono_of_mem_nhdsWithin hU
  have zero (j : ℕ) (x : ℂ) (hx : x ∈ D) : H j m x = 0 :=
    (valH _ _ x hx).trans (last _ _)
  have step (j i : ℕ) (hi : i < m) (x : ℂ) (hx : x ∈ D) :
      H (j+1) i x ^ 2 = H j (i+1) x - H j 0 x := by
    rw [valH _ _ x hx,valH _ _ x hx,valH _ _ x hx]
    exact sq j i hi _
  refine ⟨H,?_,zero,step,?_⟩
  · intro j i hi
    induction j generalizing i with
    | zero =>
      intro x hx
      rcases hi.lt_or_eq with b|rfl
      · apply ((critical_entire i).analyticAt x).congr
        filter_upwards [o.mem_nhds hx] with y hy using
          ((valH 0 i y hy).trans (init i b _)).symm
      apply (analyticAt_const (v:=(0:ℂ))).congr
      filter_upwards [o.mem_nhds hx] with y hy using (zero _ _ hy).symm
    | succ j ih =>
      intro x hx
      rcases hi.lt_or_eq with b|rfl
      · refine Parapuzzle.Extremal.unsquare
          ((ct _ i hi).continuousAt (o.mem_nhds hx)) ?_ ?_
        · apply ((ih (i+1) b x hx).sub (ih 0 (Nat.zero_le _) x hx)).congr
          filter_upwards [o.mem_nhds hx] with y hy using (step j i b y hy).symm
        rw [valH _ _ x hx]
        exact nz _ i b _
      apply (analyticAt_const (v:=(0:ℂ))).congr
      filter_upwards [o.mem_nhds hx] with y hy using (zero _ _ hy).symm
  intro x hx e j i hi
  exact (valH j i x hx).trans (fixed _ (center x hx e) j i hi)

end Carry

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
