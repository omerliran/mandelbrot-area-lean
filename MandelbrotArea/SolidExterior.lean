module

public import MandelbrotArea.SolidLevels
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Connectivity of the exterior

Every side of a proposed separation meets every sufficiently large
circle by the maximum modulus principle. The same argument works
after deleting finitely many points from the exterior.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

public theorem insert_point (k : IsCompact S) (u : solid S ⊆ S) (a : ℂ) :
    solid (insert a S) ⊆ insert a S := by
  intro x m
  by_contra b
  obtain ⟨e,v⟩ := not_or.mp (show ¬ (x = a ∨ x ∈ S) from b)
  obtain ⟨g,d,p,t⟩ := witness (fun j ↦ v (u j))
  obtain ⟨B,h⟩ := k.exists_bound_of_continuousOn (f:=fun z ↦ z-a)
    (continuous_id.sub continuous_const).continuousOn
  have q : 0 < ‖x-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
  obtain ⟨n,w⟩ := pow_unbounded_of_one_lt (max B 0/‖x-a‖) (one_lt_two.trans t)
  have l := m (fun z ↦ g z ^ n * (z-a))
    ((d.pow _).mul (differentiable_id.sub (differentiable_const _))) (max B 0) (le_max_right _ _) (by
    rintro z (rfl|y)
    · simp
    · rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (p _ y))).trans ((h _ y).trans (le_max_left _ _)))
  rw [norm_mul,norm_pow] at l
  exact ((div_lt_iff₀ q).mp w).not_ge l

public theorem add_points (k : IsCompact S) (u : solid S ⊆ S) (m : A.Finite) :
    solid (S ∪ A) ⊆ S ∪ A := by
  induction A, m using Set.Finite.induction_on with
  | empty => simpa
  | @insert a A h p ih =>
    rw [union_insert]
    exact insert_point (k.union p.isCompact) ih a

public lemma side (u : solid S ⊆ S)
    (o : IsOpen U) (b : U ⊆ Sᶜ) (l : Sᶜ ∩ closure U ⊆ U)
    (y : x ∈ U) (g : x ∈ ball 0 r) : (sphere 0 r ∩ U).Nonempty := by
  by_contra e
  let W := ball (0:ℂ) r ∩ U
  have m : frontier W ⊆ S := by
    rintro z ⟨a,v⟩
    by_contra s
    have i := l ⟨s,closure_mono inter_subset_right a⟩
    have j : dist z 0 ≤ r := mem_closedBall.mp (closure_minimal
      (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall a)
    have h : dist z 0 < r := j.lt_of_ne fun d ↦ e ⟨z,mem_sphere.mpr d,i⟩
    exact v (interior_maximal Subset.rfl (isOpen_ball.inter o) ⟨h,i⟩)
  refine b y (u (fun f d _ _ t ↦ ?_))
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset
    (show W ⊆ ball 0 r from inter_subset_left)) d.diffContOnCl (fun _ a ↦ t _ (m a))
    (subset_closure ⟨g,y⟩)

public theorem exterior (k : IsCompact S) (u : solid S ⊆ S) : IsPreconnected Sᶜ := by
  rintro U V o t b ⟨x,m,i⟩ ⟨y,n,j⟩
  by_contra e
  obtain ⟨r,l⟩ := ((k.insert x).insert y).isBounded.subset_ball 0
  have d : S ⊆ ball 0 r := fun _ a ↦ l (.inr (.inr a))
  have h : sphere 0 r ⊆ Sᶜ :=
    fun _ a v ↦ (mem_ball.mp (d v)).ne (mem_sphere.mp a)
  have w : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have O := k.isClosed.isOpen_compl
  have f : (sphere 0 r ∩ U).Nonempty := by
    obtain ⟨z,q,_,v⟩ := side u (O.inter o) inter_subset_left (x:=x) (by
      rintro a ⟨s,g⟩
      refine ⟨s,(b s).resolve_right fun p ↦ ?_⟩
      obtain ⟨z,m,n,t⟩ := mem_closure_iff_nhds.mp g _ (t.mem_nhds p)
      exact e ⟨z,n,t,m⟩) ⟨m,i⟩ (l (.inr (.inl rfl)))
    exact ⟨z,q,v⟩
  have g : (sphere 0 r ∩ V).Nonempty := by
    obtain ⟨z,q,_,v⟩ := side u (O.inter t) inter_subset_left (x:=y) (by
      rintro a ⟨s,g⟩
      refine ⟨s,(b s).resolve_left fun p ↦ ?_⟩
      obtain ⟨z,m,n,t⟩ := mem_closure_iff_nhds.mp g _ (o.mem_nhds p)
      exact e ⟨z,n,m,t⟩) ⟨n,j⟩ (l (.inl rfl))
    exact ⟨z,q,v⟩
  obtain ⟨z,a,p⟩ := isPreconnected_sphere w 0 r U V o t (h.trans b) f g
  exact e ⟨z,h a,p⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
