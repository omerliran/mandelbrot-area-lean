module

public import MandelbrotArea.PrimaryLiftBasic
import MandelbrotArea.DiskPullbacks
import MandelbrotArea.OmittedGrowth
import MandelbrotArea.StationaryLift
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.NormNum

/-!
# Local control of every lift along a path

Center an inverse disk at the value of the path at the chosen time.
On a connected interval mapping into its inner third, every continuous
lift agrees with one univalent inverse. The same interval works at all
depths and for every omitted point.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {c : ℂ} {K : Set ℂ} {γ : C(I,ℂ)}

/-- The distance of any lift from an omitted point changes by a factor
of at most four near the chosen time, uniformly over all iterates. -/
public theorem Omitted.local_dist (h : Omitted c K) (q : ∀ t, γ t ∉ K) (t : I) :
    ∃ V ∈ 𝓝 t, ∀ u ∈ V, ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ → ∀ a ∈ K,
      dist (η u) a ≤ 4 * dist (η t) a ∧ dist (η t) a ≤ 4 * dist (η u) a := by
  obtain ⟨R,p,sub⟩ := Metric.isOpen_iff.mp h.closed.isOpen_compl (γ t) (q t)
  have free : Expansion.misses c (γ t) R := fun i b ↦ sub b (h.marks i)
  let w (u : I) := (γ u - γ t) / (R:ℂ)
  have wc : Continuous w := (γ.continuous.sub continuous_const).div_const _
  have zero : w t = 0 := by simp [w]
  let _ : LocallyPathConnectedSpace I := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  have small : w ⁻¹' ball 0 (1/3) ∈ 𝓝 t :=
    (isOpen_ball.preimage wc).mem_nhds (by rw [mem_preimage,zero]; exact mem_ball_self (by norm_num))
  obtain ⟨V,⟨op,ht,con⟩,inc⟩ := (LocallyConnectedSpace.open_connected_basis t).mem_iff.mp small
  have inner (u) (hu : u ∈ V) : ‖w u‖ < 1/3 := mem_ball_zero_iff.mp (inc hu)
  have into : MapsTo w V disk := fun u hu ↦
    mem_ball_zero_iff.mpr ((inner u hu).trans (by norm_num))
  refine ⟨V,op.mem_nhds ht,?_⟩
  intro u hu n η cover a ha
  obtain ⟨g,hg,base⟩ := Expansion.pullback p free (cover t)
  have avoids : a ∉ g '' disk := by
    rintro ⟨v,hv,rfl⟩
    have b := h.forward.iterate n ha
    rw [hg.solves _ hv] at b
    apply sub _ b
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp hv)
  have solves (s) (hs : s ∈ V) : (quad c)^[n] ((g ∘ w) s) = γ s := by
    rw [comp_apply,hg.solves _ (into hs)]
    unfold w
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]
  have agree : EqOn (g ∘ w) η V :=
    Stationary.lift_unique con.2
      (fun i _ b ↦ by obtain ⟨s,_,e⟩ := b; exact q s (e.symm ▸ h.marks i))
      (hg.ana.continuousOn.comp wc.continuousOn into) η.continuous.continuousOn
      solves (fun s _ ↦ cover s) ht (by rw [comp_apply,zero,base])
  have sheet : Univalent.Sheet g := ⟨hg.ana,hg.inj⟩
  have bound : Univalent.stretch ‖w u‖ ≤ 4 :=
    (Univalent.stretch_mono (norm_nonneg _) (inner u hu).le (by norm_num)).trans_eq
      Univalent.stretch_third
  have l := mem_ball_zero_iff.mp (into hu)
  rw [← agree hu,comp_apply,← base]
  exact ⟨(sheet.outside avoids l).trans (mul_le_mul_of_nonneg_right bound dist_nonneg),
    (sheet.opposite avoids l).trans (mul_le_mul_of_nonneg_right bound dist_nonneg)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
