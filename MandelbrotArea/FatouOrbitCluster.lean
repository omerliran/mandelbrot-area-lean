module

public import MandelbrotArea.FatouJulia
public import MandelbrotArea.SolidLevels
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum

/-!
# Repelling boundary limits and compactness of a returning orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- No periodic point lies in the open bounded-orbit set. -/
public lemma interior_aperiodic (u : Repelling c) (p : x ∈ interior (body c))
    (d : 0 < q) : (quad c)^[q] x ≠ x := by
  intro e
  obtain ⟨B,b⟩ := interior_bound p
  have l : 1 < ‖mulAt c x q‖ := u q d x ((state _ _ _).1.trans e)
  obtain ⟨k,h⟩ := pow_unbounded_of_one_lt B l
  rw [← norm_pow,← NeutralCycle.weight_pow (show point c x q = x from e)] at h
  exact h.not_ge (b _)

/-- A limit of a returning orbit, if it is outside the Fatou set,
must be fixed by the return map. This uses openness of a nonconstant
normal limit at the initial point. -/
private lemma cluster_fixed (a : c ∈ M) (o : IsOpen U) (b : IsPreconnected U)
    (s : U ⊆ interior (body c)) (p : x ∈ U) (w : (quad c)^[q] x ∈ U)
    (m : y ∈ closure (range (fun i : ℕ ↦ (quad c)^[q*i] x)))
    (e : y ∉ interior (body c)) : (quad c)^[q] y = y := by
  obtain ⟨z,hz,tz⟩ := mem_closure_iff_seq_limit.mp m
  choose N hn using hz
  let L := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨h,h₁,_,v,_⟩ := family (Y:=fun i ↦ (quad c)^[q*N i]) L o
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ l ↦ interior_subset (s l) _)
  have eq : h x = y := tendsto_nhds_unique (v x p)
    ((tz.mono_left (Ultrafilter.of_le _)).congr (fun i ↦ (hn i).symm))
  rcases h₁.is_constant_or_isOpen b with ⟨z,k⟩|j
  · rw [← eq]
    have h₂ : (quad c)^[q] (h x) = h ((quad c)^[q] x) := by
      refine tendsto_nhds_unique (((cont_point c q).tendsto _).comp (v x p)) ((v _ w).congr' ?_)
      refine Eventually.of_forall fun i ↦ ?_
      change (quad c)^[q*N i] ((quad c)^[q] x) = (quad c)^[q] ((quad c)^[q*N i] x)
      rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm]
    exact h₂.trans ((k _ w).trans (k _ p).symm)
  · have d : h '' U ⊆ interior (body c) := by
      refine (j U Subset.rfl o).subset_interior_iff.mpr ?_
      rintro _ ⟨z,r,rfl⟩
      exact (body_compact a).isClosed.mem_of_tendsto (v z r)
        (Eventually.of_forall fun i ↦ forward (interior_subset (s r)) _)
    exact (e (d ⟨x,p,eq⟩)).elim

/-- If the only possible predecessor of a repelling fixed point in a
compact orbit closure is itself, the orbit stays uniformly away from it. -/
private lemma separated (t : Differentiable ℂ f) (k : IsCompact S)
    (m : ∀ i : ℕ, f^[i] x ∈ S) (u : f y = y) (v : 1 < ‖deriv f y‖)
    (w : ∀ z ∈ S, f z = y → z = y) (e : x ≠ y) :
    y ∉ closure (range (fun i : ℕ ↦ f^[i] x)) := by
  have g : Continuous (dslope f y) := continuous_iff_continuousAt.mpr fun z ↦
    (t.analyticAt z).dslope.continuousAt
  let V := {z | 1 < ‖dslope f y z‖}
  have o : IsOpen V := isOpen_lt continuous_const g.norm
  have r : y ∈ V := by simpa only [V,mem_ofPred_eq,dslope_same] using v
  have a : y ∉ f '' (S ∩ Vᶜ) := by
    rintro ⟨z,⟨b,j⟩,l⟩
    exact j ((w _ b l).symm ▸ r)
  obtain ⟨δ,p,b⟩ := Metric.isOpen_iff.mp
    ((k.inter_right o.isClosed_compl).image t.continuous).isClosed.isOpen_compl y a
  let ε := min δ (dist x y)
  have l (i : ℕ) : ε ≤ dist (f^[i] x) y := by
    induction i with
    | zero => exact min_le_right _ _
    | succ i ih =>
      rw [iterate_succ_apply']
      by_contra! h
      have j : f^[i] x ∈ V := by
        by_contra j
        exact b (mem_ball.mpr (h.trans_le (min_le_left _ _))) ⟨_,⟨m i,j⟩,rfl⟩
      have n := mul_le_mul_of_nonneg_right (le_of_lt (show 1 < ‖dslope f y (f^[i] x)‖ from j))
        (dist_nonneg (x:=f^[i] x) (y:=y))
      rw [one_mul,Envelope.slope_norm,u,← dist_eq_norm] at n
      exact (ih.trans n).not_gt h
  intro h
  have d : ε ≤ dist y y := closure_minimal (show range (fun i : ℕ ↦ f^[i] x) ⊆
      {z | ε ≤ dist z y} from by rintro _ ⟨i,rfl⟩; exact l i)
    (isClosed_le continuous_const (continuous_id'.dist continuous_const)) h
  rw [dist_self] at d
  exact (lt_min p (dist_pos.mpr e)).not_ge d

/-- Relative closedness of the components of the interior. -/
public lemma component_closed (p : x ∈ interior (body c))
    (m : y ∈ closure (connectedComponentIn (interior (body c)) x))
    (v : y ∈ interior (body c)) : y ∈ connectedComponentIn (interior (body c)) x := by
  let U := connectedComponentIn (interior (body c)) x
  have h : IsPreconnected U := isPreconnected_connectedComponentIn
  have k : IsPreconnected (closure U ∩ interior (body c)) :=
    h.subset_closure (subset_inter subset_closure (connectedComponentIn_subset _ _))
      inter_subset_left
  exact k.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn p),p⟩
    inter_subset_right ⟨m,v⟩

/-- When every cycle repels, a returning Fatou component contains the
entire compact closure of the orbit under the return. -/
public theorem compact_return (a : c ∈ M) (u : Repelling c) (p : x ∈ interior (body c))
    (d : 0 < q) (w : MapsTo ((quad c)^[q]) (connectedComponentIn (interior (body c)) x)
      (connectedComponentIn (interior (body c)) x)) :
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ connectedComponentIn (interior (body c)) x ∧ x ∈ S ∧
      MapsTo ((quad c)^[q]) S S := by
  let U := connectedComponentIn (interior (body c)) x
  let f := (quad c)^[q]
  let T := range (fun i : ℕ ↦ (quad c)^[q*i] x)
  have p₀ : x ∈ U := mem_connectedComponentIn p
  have s : U ⊆ interior (body c) := connectedComponentIn_subset _ _
  have j : T = range (fun i : ℕ ↦ f^[i] x) := by simp only [T,f,iterate_mul]
  have r : T ⊆ U := by
    rw [j]
    rintro _ ⟨i,rfl⟩
    exact (w.iterate i) p₀
  have l : MapsTo f T T := by
    rw [j]
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,iterate_succ_apply' _ _ _⟩
  have k : IsCompact (closure T) := (body_compact a).of_isClosed_subset isClosed_closure
    (closure_minimal ((r.trans s).trans interior_subset) (body_compact a).isClosed)
  refine ⟨closure T,k,?_,subset_closure ⟨0,rfl⟩,l.closure (entire c q).continuous⟩
  intro y m
  refine component_closed p (closure_mono r m) ?_
  by_contra v
  have fix (z) (b : z ∈ closure T) (e : z ∉ interior (body c)) : f z = z :=
    cluster_fixed a isOpen_interior.connectedComponentIn isPreconnected_connectedComponentIn
      s p₀ (w p₀) b e
  have b := fix y m v
  have g : 1 < ‖deriv f y‖ := by
    rw [show deriv f y = _ from (state c y q).2.deriv]
    exact u q d y ((state _ _ _).1.trans b)
  have pre (z) (h : z ∈ closure T) (e : f z = y) : z = y := by
    apply (fix z h ?_).symm.trans e
    intro z₀
    exact v (e ▸ show f z ∈ interior (body c) from interior_forward z₀ q)
  have n (i : ℕ) : f^[i] x ∈ closure T := subset_closure (j.symm ▸ mem_range_self i)
  exact separated (entire c q) k n b g pre (fun e ↦ v (e ▸ p)) (j ▸ m)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
