module

public import MandelbrotArea.BaseDiagonalBasic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Joining folded points close to a mark

Lift the punctured disk to a half-plane, join there and project back.
Continuity of the fold at the mark keeps the projected path clear of the test.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M U S : Set ℂ} {c z y : ℂ} {r : ℝ} {D₁ : C(ℂ,ℂ)}

private lemma punctured_join (p : 0 < r) (hz : z ∈ ball c r) (nz : z ≠ c)
    (hy : y ∈ ball c r) (ny : y ≠ c) : JoinedIn (ball c r \ {c}) z y := by
  let V := {w : ℂ | w.re < Real.log r}
  let F := fun w : ℂ ↦ c + Complex.exp w
  have lift : ∀ x ∈ ball c r, x ≠ c → x ∈ F '' V := by
    intro x hx ne
    refine ⟨Complex.log (x-c), ?_, ?_⟩
    · change (Complex.log (x-c)).re < Real.log r
      rw [Complex.log_re]
      rw [mem_ball, dist_eq_norm] at hx
      exact Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) hx
    · unfold F
      rw [Complex.exp_log (sub_ne_zero.mpr ne), add_comm, sub_add_cancel]
  have nonempty : V.Nonempty := (Set.image_nonempty.mp ⟨z, lift z hz nz⟩)
  have conn : IsPathConnected (F '' V) :=
    ((convex_halfSpace_re_lt _).isPathConnected nonempty).image
      (continuous_const.add Complex.continuous_exp)
  refine (conn.joinedIn z (lift z hz nz) y (lift y hy ny)).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  unfold F
  constructor
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt p).mp hw
  · simp [Complex.exp_ne_zero]

public theorem dual_connect (f : M.Finite) (k : c ∈ M)
    (d : MapsTo D₁ Mᶜ U) (q : D₁ c = c) (s : Sᶜ ∈ 𝓝 c) :
    ∃ V ∈ 𝓝 c, ∀ ⦃z y⦄, z ∈ V → z ∉ M → y ∈ V → y ∉ M →
      JoinedIn (U ∩ Sᶜ) (D₁ z) (D₁ y) := by
  have clear : (M \ {c})ᶜ ∈ 𝓝 c :=
    f.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have near : D₁ ⁻¹' Sᶜ ∈ 𝓝 c :=
    D₁.continuous.continuousAt.preimage_mem_nhds (by rwa [q])
  obtain ⟨r, p, sub⟩ := Metric.mem_nhds_iff.mp (inter_mem clear near)
  refine ⟨ball c r, ball_mem_nhds c p, ?_⟩
  intro z y hz nz hy ny
  have path := punctured_join p hz (fun e ↦ nz (e.symm ▸ k)) hy (fun e ↦ ny (e.symm ▸ k))
  refine (path.map D₁.continuous.continuousOn).mono ?_
  rintro _ ⟨w, ⟨hw, ne⟩, rfl⟩
  exact ⟨d (fun h ↦ (sub hw).1 ⟨h, ne⟩), (sub hw).2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
