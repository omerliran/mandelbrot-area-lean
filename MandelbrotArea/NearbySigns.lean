module

public import MandelbrotArea.SignTransfer
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local square root transport

For a sufficiently small move outside a compact set the normalized
ratio lies in the slit plane everywhere on the set. The principal
square root therefore gives a continuous transfer.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


@[expose] public def ratio (b x y z : ℂ) := factor b y z / factor b x z
@[expose] public def localRoot (b x y z : ℂ) := Complex.sqrt (ratio b x y z)

public lemma small (k : IsCompact A) (m : b ∈ A) (l : x ∉ A) :
    ∀ᶠ y in 𝓝 x, Transfer A b x y (localRoot b x y) := by
  let T := fun q : ℂ × ℂ ↦ ratio b x q.1 q.2
  have d : x-b ≠ 0 := sub_ne_zero.mpr (fun e ↦ l (e.symm ▸ m))
  have o : {(x:ℂ)} ×ˢ A ⊆ interior (T ⁻¹' Complex.slitPlane) := by
    rintro ⟨v,z⟩ ⟨h,a⟩
    change v = x at h
    subst v
    have t : ContinuousAt T (x,z) :=
      ((continuous_fst.sub continuous_snd).continuousAt.div
        (continuous_fst.sub continuous_const).continuousAt d).div
        ((continuous_const.sub continuous_snd).div_const _).continuousAt (nonzero l m a)
    exact mem_interior_iff_mem_nhds.mpr
      (t (Complex.isOpen_slitPlane.mem_nhds (by
        change factor b x z / factor b x z ∈ Complex.slitPlane
        rw [div_self (nonzero l m a)]; exact Complex.one_mem_slitPlane)))
  obtain ⟨U,V,a,_,u,v,j⟩ := generalized_tube_lemma isCompact_singleton k isOpen_interior o
  filter_upwards [a.mem_nhds (u (mem_singleton x)),k.isClosed.isOpen_compl.mem_nhds l] with y h g
  have C : ContinuousOn (ratio b x y) A :=
    ((continuous_const.sub continuous_id).div_const _).continuousOn.div
      ((continuous_const.sub continuous_id).div_const _).continuousOn (fun _ z ↦ nonzero l m z)
  have w : y-b ≠ 0 := sub_ne_zero.mpr (fun e ↦ g (e.symm ▸ m))
  refine ⟨Complex.continuousOn_sqrt.comp C (fun z q ↦
    interior_subset (s:=T ⁻¹' Complex.slitPlane) (j (show (y,z) ∈ U ×ˢ V from ⟨h,v q⟩))),?_,fun z q ↦ ?_⟩
  · simp only [localRoot,ratio,factor,div_self d,div_self w,div_one,Complex.sqrt_one]
  simp only [localRoot,ratio,Complex.sqrt,Complex.cpow_ofNat_inv_pow,div_mul_cancel₀ _ (nonzero l m q)]

public lemma localRoot_cont (m : b ∈ A) (l : x ∉ A) (a : p ∈ A) :
    Tendsto (fun y ↦ localRoot b x y p) (𝓝 x) (𝓝 1) := by
  have d : x-b ≠ 0 := sub_ne_zero.mpr (fun e ↦ l (e.symm ▸ m))
  have c : ContinuousAt (fun y ↦ ratio b x y p) x :=
    ((continuous_id.sub continuous_const).continuousAt.div
      (continuous_id.sub continuous_const).continuousAt d).div_const _
  have t : ratio b x x p = 1 := div_self (nonzero l m a)
  have j := c.tendsto
  rw [t] at j
  simpa only [comp_def,Complex.sqrt_one,localRoot] using
    (Complex.continuousAt_sqrt (z:=1) (by simp)).tendsto.comp j

public theorem move (k : IsCompact A) (m : b ∈ A) (d : IsPreconnected D)
    (t : Disjoint D A) (u : x ∈ D) (v : y ∈ D) : ∃ f, Transfer A b x y f := by
  refine d.induction₂' (fun x y ↦ ∃ f, Transfer A b x y f) ?_ ?_ u v
  · intro x a
    filter_upwards [mem_nhdsWithin_of_mem_nhds (small k m (disjoint_left.mp t a)),
      self_mem_nhdsWithin] with y h j using ⟨⟨_,h⟩,⟨_,h.symm m (disjoint_left.mp t j)⟩⟩
  rintro _ _ _ _ _ _ ⟨_,s⟩ ⟨_,q⟩
  exact ⟨_,s.trans q⟩

end
end MandelbrotArea.Periods.Renorm.Separation
