module

public import MandelbrotArea.RescaleClusterRim
public import MandelbrotArea.SolidRoots
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Ring

/-!
# A logarithm on one of a family of disjoint rotations

If the rotated copies enclose the origin, the component of their filled
union containing the origin has a connected invariant outer boundary.
This is incompatible with its decomposition among disjoint copies.
-/

open Set

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan

open Envelope Visits.Rescaling.Span

private lemma rotates {ζ : ℂ} {S : Set ℂ} (m : MapsTo (ζ * ·) S S) (i : ℕ) :
    MapsTo (ζ ^ i * ·) S S := by
  induction i with
  | zero =>
    intro x hx
    simpa using hx
  | succ i ih =>
    intro x hx
    change ζ ^ (i+1) * x ∈ S
    rw [pow_succ', mul_assoc]
    exact m (ih hx)

private lemma invariant_boundary {B : Set ℂ} {ζ : ℂ} {r : ℕ}
    (hr : 1 ≤ r) (e : ζ ^ r = 1) (k : IsCompact B) (m : MapsTo (ζ * ·) B B)
    (o : (0 : ℂ) ∈ solid B) :
    ∃ S : Set ℂ, IsConnected S ∧ S ⊆ B ∧ MapsTo (ζ * ·) S S := by
  let X := connectedComponentIn (solid B) 0
  have x₀ : (0 : ℂ) ∈ X := mem_connectedComponentIn o
  have sub : X ⊆ solid B := connectedComponentIn_subset _ _
  have con : IsPreconnected X := isPreconnected_connectedComponentIn
  have cl : IsClosed X := closure_subset_iff_isClosed.mp
    (con.closure.subset_connectedComponentIn (subset_closure x₀)
      (closure_minimal sub (Envelope.closed B)))
  have cp : IsCompact X := (Envelope.compact k).of_isClosed_subset cl sub
  have fd : Differentiable ℂ (ζ * ·) := (differentiable_const ζ).mul differentiable_id
  have mx : MapsTo (ζ * ·) X X := by
    refine mapsTo_iff_image_subset.mpr ((con.image _ fd.continuous.continuousOn
      ).subset_connectedComponentIn ?_ ?_)
    · exact ⟨0,x₀,mul_zero _⟩
    · rintro _ ⟨_,a,rfl⟩
      exact Envelope.image fd m (sub a)
  have ms := Envelope.image fd mx
  have eq : (ζ * ·) ⁻¹' solid X = solid X := by
    refine Subset.antisymm (fun z hz ↦ ?_) ms
    have h : ζ ^ (r-1) * (ζ * z) ∈ solid X := rotates ms (r-1) hz
    rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr, e, one_mul] at h
  refine ⟨frontier (solid X), ⟨nonempty_frontier_iff.mpr
    ⟨⟨0,Envelope.subset X x₀⟩,(Envelope.compact cp).ne_univ⟩,
    ClusterPath.shell cp con⟩, ?_, ?_⟩
  · intro z hz
    have zx : z ∈ X := Envelope.rim cl hz
    apply Envelope.rim k.isClosed
    refine ⟨subset_closure (sub zx),fun v ↦ hz.2 (interior_mono (Envelope.subset X) ?_)⟩
    apply mem_interior_iff_mem_nhds.mpr
    unfold X
    rw [connectedComponentIn_eq zx]
    exact connectedComponentIn_mem_nhds (mem_interior_iff_mem_nhds.mp v)
  · have h := fd.continuous.frontier_preimage_subset (solid X)
    rw [eq] at h
    exact h

private lemma rotation_exterior {C : Set ℂ} {ζ : ℂ} {r : ℕ}
    (hr : 1 < r) (e : ζ ^ r = 1) (k : IsCompact C)
    (d : ∀ i ∈ Ioo 0 r, ∀ z ∈ C, ζ ^ i * z ∉ C) :
    (0 : ℂ) ∉ solid C := by
  let D := ⋃ i ∈ Ioo 0 r, (ζ ^ i * ·) '' C
  have kd : IsCompact D := (finite_Ioo 0 r).isCompact_biUnion fun i _ ↦
    k.image (continuous_const.mul continuous_id)
  have one {z : ℂ} (hz : z ∈ C) : ζ * z ∈ D :=
    mem_biUnion ⟨Nat.zero_lt_one,hr⟩ ⟨z,hz, by rw [pow_one]⟩
  have m : MapsTo (ζ * ·) (C ∪ D) (C ∪ D) := by
    rintro x (hx|hx)
    · exact Or.inr (one hx)
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_iUnion₂.mp hx
    change ζ * (ζ ^ i * y) ∈ C ∪ D
    rw [← mul_assoc, ← pow_succ']
    rcases (show i + 1 ≤ r from hi.2).eq_or_lt with h|h
    · rw [h,e,one_mul]
      exact Or.inl hy
    · exact Or.inr (mem_biUnion (show i+1 ∈ Ioo 0 r from ⟨Nat.succ_pos _,h⟩)
        ⟨y,hy,rfl⟩)
  intro o
  obtain ⟨S,hs,sub,s⟩ := invariant_boundary hr.le e (k.union kd) m
    (Envelope.mono subset_union_left o)
  have meet : (S ∩ C).Nonempty := by
    obtain ⟨z,hz⟩ := hs.nonempty
    rcases sub hz with h|h
    · exact ⟨z,hz,h⟩
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_iUnion₂.mp h
    have a : ζ ^ (r-i) * (ζ ^ i * y) ∈ S := rotates s _ hz
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hi.2.le, e, one_mul] at a
    exact ⟨y,a,hy⟩
  obtain ⟨z,hz,hc⟩ := meet
  obtain ⟨x,_,u,v⟩ := isPreconnected_closed_iff.mp hs.isPreconnected C D
    k.isClosed kd.isClosed sub ⟨z,hz,hc⟩ ⟨ζ * z,s hz,one hc⟩
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_iUnion₂.mp v
  exact d i hi y hy u

/-- A compact set avoiding zero admits a continuous logarithm of the identity
if it misses all its nontrivial rotations of a given finite order. -/
public theorem rotation_log {C : Set ℂ} {r : ℕ} (hr : 1 < r) (k : IsCompact C)
    (n : ∀ z ∈ C, z ≠ 0)
    (d : ∀ i : ℕ, ¬ r ∣ i → ∀ z ∈ C,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * i / r) * z ∉ C) :
    ∃ H : ℂ → ℂ, ContinuousOn H C ∧ ∀ z ∈ C, Complex.exp (H z) = z := by
  rcases C.eq_empty_or_nonempty with h|⟨z,hz⟩
  · exact ⟨fun _ ↦ 0,continuous_const.continuousOn,by simp [h]⟩
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / r)
  have power (i : ℕ) : ζ ^ i = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * i / r) := by
    unfold ζ
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have nz : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt hr))
  have e : ζ ^ r = 1 := by
    rw [power, mul_div_cancel_right₀ _ nz, Complex.exp_two_pi_mul_I]
  have no : (0 : ℂ) ∉ solid C := rotation_exterior hr e k fun i hi ↦ by
    rw [power]
    exact d i (Nat.not_dvd_of_pos_of_lt hi.1 hi.2)
  have full : solid (solid C) ⊆ solid C :=
    fun _ v F t R p w ↦ v F t R p (fun _ x ↦ x F t R p w)
  obtain ⟨g,c,a,b,_⟩ := Envelope.avoid (Envelope.compact k) full (finite_singleton 0)
    (disjoint_singleton_right.mpr no)
  let f : C(ℂ,ℂ) := ⟨g,c⟩
  have start : Complex.exp (Complex.log z) = f z :=
    (Complex.exp_log (n z hz)).trans (a z (Envelope.subset C hz)).symm
  obtain ⟨H,⟨_,lift⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := z) (e₀ := Complex.log z) start b
  exact ⟨H,H.continuous.continuousOn,fun x hx ↦
    (congrFun lift x).trans (a x (Envelope.subset C hx))⟩

end MandelbrotArea.Periods.Renorm.Coverage.Fan
