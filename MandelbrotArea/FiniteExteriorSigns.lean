module

public import MandelbrotArea.FiniteExteriorBasic
import MandelbrotArea.DiskSystemCompact
import MandelbrotArea.DiskSystemMarks

/-!
# Marks and signs in the finite disk systems

At every permitted stage each primary disk contains its own label and
no other. On a positive leg the quadratic map is injective, which
separates the disk from its negative.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k u₀ : ℕ} {x z : ℂ} {r s : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}

public theorem MarkedBlock.mark (h : MarkedBlock r b m n x ψ φ s G k P) (a : i ≤ m)
    (q : u₀ ≤ 8*(m+1)) :
    (quad x)^[i] 0 ∈ interior (hole m x ψ φ s G k u₀ i) := by
  have d : 0+1+(k + turns m i u₀) ≤ n := by
    have := turns_bound a q
    have := h.block.depth
    omega
  simpa only [zero_mul,zero_add,hole] using
    h.block.legs.orbit h.block.frame h.block.slice a (l := 0) d

public theorem MarkedBlock.hole_disjoint (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (d : j ≤ m) (e : i ≠ j) (u v : ℕ) :
    Disjoint (hole m x ψ φ s G k u i) (hole m x ψ φ s G k v j) := by
  rcases lt_or_gt_of_ne e with p | p
  · exact h.block.legs.piece_disjoint h.block.frame.base p d s _ _
  exact (h.block.legs.piece_disjoint h.block.frame.base p a s _ _).symm

public theorem MarkedBlock.primary_mark (h : MarkedBlock r b m n x ψ φ s G k P)
    (a : i ≤ m) (q : u₀ ≤ 8*(m+1)) (v : z ∈ hole m x ψ φ s G k u₀ i)
    (e : z ∈ labels m x) : z = (quad x)^[i] 0 := by
  obtain ⟨j,d,rfl⟩ := e
  by_cases p : i = j
  · rw [p]
  exact (disjoint_left.mp (h.hole_disjoint a d p u₀ u₀) v (interior_subset (h.mark d q))).elim

private lemma Legs.quad_inj (h : Legs m x ψ φ G) (p : 0 < i) (a : i ≤ m) :
    InjOn (quad x) (G i '' disk) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
  have t := congrArg ((quad x)^[m-i]) e
  rw [← iterate_succ_apply,← iterate_succ_apply,show (m-i).succ = m+1-i by omega,
    h.lift i p a u hu,h.lift i p a v hv] at t
  have eq : G 0 u = G 0 v := by rw [h.first]; exact t
  exact congrArg (G i) ((h.chart 0 (Nat.zero_le m)).bij.injOn hu hv eq)

public theorem MarkedBlock.opposite (h : MarkedBlock r b m n x ψ φ s G k P)
    (p : 0 < i) (a : i ≤ m) (q : u₀ ≤ 8*(m+1)) :
    Disjoint (hole m x ψ φ s G k u₀ i) (Neg.neg ⁻¹' hole m x ψ φ s G k u₀ i) := by
  have inj : InjOn (quad x) (hole m x ψ φ s G k u₀ i) :=
    (h.block.legs.quad_inj p a).mono (image_mono inter_subset_left)
  refine disjoint_left.mpr ?_
  intro z v w
  have e : -z = z := inj w v (by simp only [quad,neg_sq])
  exact disjoint_left.mp (h.hole_disjoint (Nat.zero_le m) a p.ne u₀ u₀)
    (interior_subset (h.mark (Nat.zero_le m) q)) (neg_eq_self.mp e ▸ v)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
