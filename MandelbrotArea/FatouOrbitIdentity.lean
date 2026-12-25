module

public import MandelbrotArea.FatouOrbitCluster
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
import Mathlib.Order.Filter.Curry

/-!
# Normal limits of differences of return times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope Tip

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- Two increasing times have the same normal limit. Taking a limit of
the time differences and evaluating at moving starting points gives a
map that agrees with the identity on an open set. -/
private lemma differences (u : Repelling c) (d : 0 < q) (o : IsOpen U)
    (b : IsPreconnected U) (s : U ⊆ interior (body c))
    (k : IsCompact S) (r : S ⊆ U) (p : x ∈ S) (w : MapsTo ((quad c)^[q]) S S) :
    ∃ L : Ultrafilter (ℕ × ℕ), (∀ᶠ i in (L : Filter (ℕ × ℕ)), i.1 < i.2) ∧
      ∀ z ∈ U, Tendsto (fun i : ℕ × ℕ ↦ (quad c)^[q*(i.2-i.1)] z)
        (L : Filter (ℕ × ℕ)) (𝓝 z) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let A := (F : Filter ℕ)
  have : (A.curry A).NeBot := by
    refine ⟨fun e ↦ ?_⟩
    have w : ∀ᶠ _i in A.curry A, False := by rw [e]; simp
    exact (eventually_curry_iff.mp w).exists.choose_spec.exists.choose_spec
  let L := Ultrafilter.of (A.curry A)
  have ab : (L : Filter (ℕ × ℕ)) ≤ A ×ˢ A := (Ultrafilter.of_le (A.curry A)).trans curry_le_prod
  have lt : ∀ᶠ i in (L : Filter (ℕ × ℕ)), i.1 < i.2 := by
    apply Eventually.filter_mono (Ultrafilter.of_le (A.curry A))
    exact eventually_curry_iff.mpr (Eventually.of_forall fun i ↦
      (eventually_gt_atTop i).filter_mono (Ultrafilter.of_le _))
  obtain ⟨h,hu,_,v,_⟩ := family (Y:=fun i ↦ (quad c)^[q*i]) F o
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ l ↦ interior_subset (s l) _)
  have m : h x ∈ U := by
    apply r
    apply k.isClosed.mem_of_tendsto (v x (r p))
    refine Eventually.of_forall fun i ↦ ?_
    rw [iterate_mul]
    exact (w.iterate i) p
  have j : IsOpen (h '' U) := by
    rcases hu.is_constant_or_isOpen b with ⟨y,e⟩|f
    · exfalso
      apply interior_aperiodic u (s m) d
      have a : (quad c)^[q] (h x) = h ((quad c)^[q] x) := by
        refine tendsto_nhds_unique (((cont_point c q).tendsto _).comp (v x (r p)))
          ((v _ (r (w p))).congr' ?_)
        refine Eventually.of_forall fun i ↦ ?_
        change (quad c)^[q*i] ((quad c)^[q] x) = (quad c)^[q] ((quad c)^[q*i] x)
        rw [← iterate_add_apply,← iterate_add_apply,Nat.add_comm]
      exact a.trans ((e _ (r (w p))).trans (e _ (r p)).symm)
    exact f U Subset.rfl o
  obtain ⟨g,gu,_,g₀,g₁⟩ := family (Y:=fun i : ℕ × ℕ ↦ (quad c)^[q*(i.2-i.1)]) L o
    (fun _ ↦ (iterate_entire _ _).mono (subset_univ _))
    (fun _ _ l ↦ interior_subset (s l) _)
  have eq : EqOn g id (h '' U ∩ U) := by
    rintro _ ⟨⟨z,l,rfl⟩,hz⟩
    have t := g₁ _ hz _ ((v z l).comp (tendsto_fst.mono_left ab))
    refine tendsto_nhds_unique t (((v z l).comp (tendsto_snd.mono_left ab)).congr' ?_)
    filter_upwards [lt] with i e
    change (quad c)^[q*i.2] z = (quad c)^[q*(i.2-i.1)] ((quad c)^[q*i.1] z)
    rw [← iterate_add_apply,← Nat.mul_add,Nat.sub_add_cancel e.le]
  have a := gu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id b m
    (eq.eventuallyEq_of_mem ((j.inter o).mem_nhds ⟨mem_image_of_mem _ (r p),m⟩))
  exact ⟨L,lt,fun z l ↦ by simpa only [show g z = z from a l] using g₀ z l⟩

/-- There are positive powers of the return as close to the identity
as desired, including their derivatives, on any prescribed compact
subset of the component. -/
public theorem near_identity (u : Repelling c) (d : 0 < q) (o : IsOpen U)
    (b : IsPreconnected U) (s : U ⊆ interior (body c))
    (k : IsCompact S) (r : S ⊆ U) (p : x ∈ S) (w : MapsTo ((quad c)^[q]) S S)
    (l : IsCompact V) (h : V ⊆ U) (e : 0 < ε) :
    ∃ i : ℕ, 0 < i ∧ ∀ z ∈ V, dist ((quad c)^[q*i] z) z < ε ∧
      ‖deriv ((quad c)^[q*i]) z - 1‖ < 1/4 := by
  obtain ⟨L,t,v⟩ := differences u d o b s k r p w
  let Y := fun i : ℕ × ℕ ↦ (quad c)^[q*(i.2-i.1)]
  have a : TendstoLocallyUniformlyOn Y id (L : Filter (ℕ × ℕ)) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro δ g x v₀
    have q₀ : 0 < δ/4 := by positivity
    let T := {z | z ∈ U ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f U →
      (∀ y ∈ U, ‖f y‖ ≤ 2) → dist (f z) (f x) ≤ δ/4}
    have a₀ : T ∈ 𝓝 x := small_motion o v₀ q₀
    refine ⟨ball x (δ/4) ∩ T,mem_nhdsWithin_of_mem_nhds
      (inter_mem (ball_mem_nhds _ q₀) a₀),?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (v x v₀) _ q₀] with i f
    intro z m
    have b₀ : dist (Y i z) (Y i x) ≤ δ/4 := m.2.2 _ ((iterate_entire _ _).mono (subset_univ _))
      (fun _ l ↦ interior_subset (s l) _)
    change dist (Y i x) x < δ/4 at f
    change dist z (Y i z) < δ
    linarith only [dist_triangle z x (Y i z),dist_triangle (Y i z) (Y i x) x,
      dist_comm x (Y i z),mem_ball.mp m.1,b₀,f,g]
  have a' := a.deriv (Eventually.of_forall fun i ↦ (entire _ _).differentiableOn) o
  obtain ⟨i,n,m,m'⟩ := (t.and ((Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp a V h l) _ e).and
      (Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp a' V h l)
        (1/4) (by norm_num)))).exists
  refine ⟨i.2-i.1,Nat.sub_pos_of_lt n,fun z r ↦ ⟨(dist_comm _ _).trans_lt (m z r),?_⟩⟩
  simpa only [deriv_id,Function.comp_apply,dist_eq_norm,Y] using
    ((dist_comm _ _).trans_lt (m' z r))

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
