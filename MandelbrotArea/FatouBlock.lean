module

public import MandelbrotArea.FatouJulia
public import MandelbrotArea.RegularJulia
public import MandelbrotArea.SummableTransversality
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform growth on long blocks of the postcritical closure
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence.Fatou
noncomputable section

open Expansion Julia Envelope

variable {c x y z a b : ℂ} {n m k q i j : ℕ} {r R B ε δ : ℝ} {U V S : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {Y : ι → ℂ → ℂ} {L : Ultrafilter ι}

/-- The postcritical closure is forward invariant. -/
public lemma post_forward (x : ℂ) (u : x ∈ closure (post c)) (n : ℕ) :
    point c x n ∈ closure (post c) := by
  suffices m : MapsTo (fun z ↦ point c z n) (post c) (post c) from
    m.closure (cont_point c n) u
  rintro _ ⟨j,rfl⟩
  exact ⟨n+j,by simp only [point,critical_eq,iterate_add_apply]⟩

/-- Growth is uniform over all sufficiently long blocks, including
blocks starting anywhere on the postcritical closure. -/
public theorem block_growth (h : Nonrecurrent c) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ closure (post c), B ≤ ‖mulAt c x n‖ := by
  obtain ⟨U,s⟩ := h.shield
  have k := (body_compact h.mem).of_isClosed_subset isClosed_closure
    (h.post_boundary.trans (body_compact h.mem).isClosed.frontier_subset)
  by_contra! v
  choose N m x p d using frequently_atTop.mp v
  obtain ⟨z,e,T,t,u⟩ := k.tendsto_subseq (fun i ↦ post_forward _ (p i) (N i))
  obtain ⟨r,q,f⟩ := s.grows_near (h.post_boundary e) b
  have l : Tendsto N atTop atTop := tendsto_atTop_mono m tendsto_id
  obtain ⟨i,a,j⟩ := (((l.comp t.tendsto_atTop).eventually f).and
    (Metric.tendsto_nhds.mp u r q)).exists
  exact (d (T i)).not_ge (a _ (p _) j)

/-- Split into fixed blocks, with a single final block of length
between N and 2N. No pointwise bound on short derivatives is used. -/
public lemma dyadic_blocks (p : 0 < n)
    (d : ∀ m ≥ n, ∀ x ∈ closure (post c), 2 ≤ ‖mulAt c x m‖)
    (b : 1 < B) (k : B^(2*n) ≤ 2) (v : n ≤ m) :
    ∀ x ∈ closure (post c), B^m ≤ ‖mulAt c x m‖ := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x e
    by_cases t : m ≤ 2*n
    · exact (pow_le_pow_right₀ b.le t).trans (k.trans (d m v x e))
    have l := ih (m-n) (by omega) (by omega) x e
    have a := d n le_rfl _ (post_forward _ e (m-n))
    have w := (pow_le_pow_right₀ b.le (show n ≤ 2*n by omega)).trans k
    have z := mul_le_mul (w.trans a) l (pow_nonneg (one_pos.trans b).le _) (norm_nonneg _)
    rwa [← pow_add,← norm_mul,← NeutralCycle.weight_add,Nat.add_sub_of_le v] at z

public lemma some_base (n : ℕ) : ∃ b : ℝ, 1 < b ∧ b^(2*n) ≤ 2 := by
  have v : ∀ᶠ b in 𝓝[>] (1:ℝ), b^(2*n) < 2 :=
    ((continuousAt_id.pow (2*n)).continuousWithinAt (s:=Ioi (1:ℝ))).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨b,t,h⟩ := (v.and self_mem_nhdsWithin).exists
  exact ⟨b,h,t.le⟩

public theorem expanding (h : Nonrecurrent c) : Expanding c := by
  obtain ⟨N,u⟩ := eventually_atTop.mp (block_growth h two_pos)
  obtain ⟨b,d,e⟩ := some_base (N+1)
  refine ⟨b,d,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with n j
  exact dyadic_blocks (Nat.succ_pos N) (fun m v ↦ u m (by omega)) d e j c (subset_closure ⟨0,rfl⟩)

end
end MandelbrotArea.Periods.Renorm.Recurrence.Fatou
