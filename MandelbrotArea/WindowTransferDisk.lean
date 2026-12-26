module

public import MandelbrotArea.WindowTransferBasic
import MandelbrotArea.SimpleSeparate
import MandelbrotArea.KoebeGrowth
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disk coordinates on a bounded polynomial sublevel

The component through the marked point contains the closure of the
window. Cauchy's estimate on concentric disks bounds the derivative
of the polynomial in this chart even at a nonzero critical value.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

/-- A disk chart of a larger polynomial sublevel containing the closed window. -/
public theorem chart {B : ℂ[X]} {D : Set ℂ} {L : ℝ} {a : ℂ}
    (p : 0 < B.natDegree) (l : 0 < L) (c : IsPreconnected D)
    (o : a ∈ D) (b : ∀ z ∈ D, ‖B.eval z‖ ≤ L) :
    ∃ (V : Set ℂ) (φ : ℂ → ℂ), DiskMap φ V ∧ φ 0 = a ∧ closure D ⊆ V ∧
      ∀ z ∈ V, ‖B.eval z‖ ≤ 2*L := by
  let U := {z : ℂ | ‖B.eval z‖ < 2*L}
  have op : IsOpen U := isOpen_lt B.continuous.norm continuous_const
  have bd : Bornology.IsBounded U := by
    have k := (B.isProperMap_eval (natDegree_pos_iff_degree_pos.mp p)).isCompact_preimage
      (isCompact_closedBall (0:ℂ) (2*L))
    exact k.isBounded.subset fun z h ↦ mem_closedBall_zero_iff.mpr (le_of_lt h)
  have sub : closure D ⊆ U := by
    have s : closure D ⊆ {z | ‖B.eval z‖ ≤ L} :=
      closure_minimal (fun z i ↦ b z i) (isClosed_le B.continuous.norm continuous_const)
    exact fun _ i ↦ (show ‖B.eval _‖ ≤ L from s i).trans_lt (by linarith)
  have full : ∀ F ⊆ U, IsCompact F → IsConnected F → Envelope.solid F ⊆ U := by
    intro F s k r
    obtain ⟨x,i,m⟩ := k.exists_isMaxOn r.nonempty B.continuous.norm.continuousOn
    exact fun _ v ↦ (v B.eval B.differentiable _ (norm_nonneg (B.eval x))
      (fun _ j ↦ m j)).trans_lt (s i)
  have v := c.closure.subset_connectedComponentIn (subset_closure o) sub
  have h := connectedComponentIn_subset U a
  obtain ⟨φ,d,e⟩ := riemann op.connectedComponentIn isPreconnected_connectedComponentIn
    (bd.subset h) (v (subset_closure o)) (component_hull full)
  exact ⟨_,φ,d,e,v,fun _ i ↦ le_of_lt (h i)⟩

/-- A bound for the physical displacement from the center in terms of
the polynomial derivative there and the chart radius of the point. -/
public theorem chart_estimate {B : ℂ[X]} {V : Set ℂ} {φ : ℂ → ℂ} {L t : ℝ} {x : ℂ}
    (l : 0 < L) (u : 0 < t) (v : t < 1) (s : DiskMap φ V)
    (b : ∀ z ∈ V, ‖B.eval z‖ ≤ 2*L) (i : x ∈ V) (h : ‖invFunOn φ disk x‖ ≤ t) :
    dist x (φ 0) * ‖deriv (fun z => B.eval z) (φ 0)‖ ≤ 2 * L / (1-t)^2 := by
  let f := B.eval ∘ φ
  have d : DifferentiableOn ℂ f disk :=
    B.differentiable.comp_differentiableOn s.analytic.differentiableOn
  have m : ‖deriv f 0‖ ≤ 2*L := by
    have lim : Tendsto (fun r : ℝ ↦ ‖deriv f 0‖ * r) (𝓝[<] 1) (𝓝 (‖deriv f 0‖ * 1)) :=
      tendsto_const_nhds.mul nhdsWithin_le_nhds
    rw [mul_one] at lim
    refine le_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds v)]
      with r hr lo
    have sub : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball hr
    have pr := u.trans lo
    exact (le_div_iff₀ pr).mp (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
      (d.diffContOnCl_ball sub) (fun _ j ↦ b _ (s.bij.mapsTo (sub (sphere_subset_closedBall j)))))
  dsimp only [f] at m
  rw [deriv_comp _ (B.differentiable _) (s.analytic _ Charts.center_mem).differentiableAt,
    norm_mul] at m
  obtain ⟨z,j,rfl⟩ := s.bij.surjOn i
  rw [s.bij.invOn_invFunOn.1 j] at h
  have k := h.trans_lt v
  rw [dist_eq_norm]
  calc
    _ ≤ ‖deriv φ 0‖ * ‖z‖ / (1-‖z‖)^2 * ‖deriv B.eval (φ 0)‖ :=
      mul_le_mul_of_nonneg_right (Univalent.growth s.analytic s.bij.injOn k) (norm_nonneg _)
    _ = ‖deriv B.eval (φ 0)‖ * ‖deriv φ 0‖ * ‖z‖ / (1-‖z‖)^2 := by ring
    _ ≤ 2 * L / (1-t)^2 := by
      apply div_le_div₀ (by positivity) _ (sq_pos_of_pos (sub_pos.mpr v)) _
      · exact (mul_le_mul_of_nonneg_right m (norm_nonneg _)).trans
          (mul_le_of_le_one_right (by positivity) k.le)
      exact pow_le_pow_left₀ (sub_nonneg.mpr v.le) (sub_le_sub_left h 1) 2

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
