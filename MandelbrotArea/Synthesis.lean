module

public import MandelbrotArea.AreaDisks
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint criterion in terms of the two coefficient series

The residual term is kept explicitly. The final implication isolates
a geometric condition on a prescribed parameter set.
-/

open Set Filter MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

@[expose] public def innerEnergy (x : ↑centers × ℕ) :=
  (x.2:ℝ)*‖Jet.value x.1 (index x.1) x.2‖^2

public theorem energy_sum :
    HasSum innerEnergy (1 - F 1 - volume.real exceptional / π) := by
  have h : volume.real attracting = π * (1 - F 1) - volume.real exceptional := by
    rw [attracting,← Grid.sum_area,period_sum.tsum_eq,area_endpoint]
  have w := Jet.all_terms.div_const π
  rw [h,sub_div,mul_div_cancel_left₀ _ Real.pi_pos.ne'] at w
  apply w.congr_fun
  rintro ⟨a,k⟩
  simp only [innerEnergy,Function.uncurry,Jet.term]
  field_simp

public theorem energy_gap_iff :
    Tendsto gridGap atTop (𝓝 0) ↔ F 1 + (∑' x, innerEnergy x) = 1 := by
  have f := measure_ne_top_of_subset (show exceptional ⊆ M from sdiff_subset) Interior.finite_M
  rw [gap_zero_iff,← measureReal_eq_zero_iff f,energy_sum.tsum_eq]
  constructor
  · intro e
    rw [e,zero_div]
    ring
  · intro e
    have t : volume.real exceptional / π = 0 := by linarith
    exact (div_eq_zero_iff.mp t).resolve_right Real.pi_pos.ne'

public theorem raw_radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
      -2 * (π:ℂ) * ((∑' x, innerEnergy x : ℝ) : ℂ) := by
  rw [Jet.radial_total,energy_sum.tsum_eq]
  have h : (∑' x : ↑centers × ℕ, Jet.term x.1 x.2) =
      π * (1 - F 1) - volume.real exceptional := by
    have t := Jet.all_terms.tsum_eq
    rw [attracting,← Grid.sum_area,period_sum.tsum_eq,area_endpoint] at t
    exact t
  rw [h]
  push_cast
  have p : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

/-- Neither a prescribed sequence of regions nor a depth map occurs here. -/
@[expose] public def covered := {c : ℂ | c ∈ M ∧ Ample c}

public theorem covered_null : volume covered = 0 := ample_null

public theorem covered_of_eventual {c : ℂ} (hc : c ∈ M) (U : ℕ → ↑components)
    (inj : Function.Injective U) {K : ℝ} (p : 0 < K)
    (h : ∀ᶠ j in atTop, score c (U j) ≤ K*((j:ℝ)+1)) : c ∈ covered := by
  obtain ⟨N,b⟩ := eventually_atTop.mp h
  refine ⟨hc,ample_of_scores (fun i ↦ U (N+i)) (fun _ _ e ↦ Nat.add_left_cancel (inj e))
    (by positivity : 0 < K*((N:ℝ)+1)) (fun j ↦ ?_)⟩
  refine (b (N+j) (by omega)).trans ?_
  rw [Nat.cast_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ (N:ℝ)*j by positivity]) p.le

public theorem covered_of_depth {d : ↑components → ℕ} {c : ℂ}
    (hc : c ∈ M) (h : AtDepth d c) : c ∈ covered := by
  obtain ⟨U,K,dep,p,small⟩ := h
  exact ⟨hc,ample_of_scores U
    (fun i j e ↦ (dep i).symm.trans ((congrArg d e).trans (dep j))) p small⟩

public theorem covered_of_successive {c : ℂ} (hc : c ∈ M) {U : ℕ → ↑components}
    {r B : ℝ} (s : Successive U r B)
    (t : Tendsto (fun j ↦ (central (U j)).val) atTop (𝓝 c)) : c ∈ covered := by
  have mono : StrictMono (fun j ↦ jac (U j)) :=
    strictMono_nat_of_lt_succ fun j ↦ (s.2.2.2 j).1.trans_lt
      (mul_lt_of_lt_one_left (jac_pos _) s.2.1)
  have d := sub_pos.mpr s.2.1
  have b := s.2.2.1
  exact ⟨hc,ample_of_scores U (fun _ _ e ↦ mono.injective (congrArg jac e))
    (by positivity : 0 < (B/(1-r))^2) fun j ↦ (s.bounded_score t j).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by simp))⟩

public theorem almost_every_growth :
    ∀ᵐ c : ℂ ∂volume, c ∈ M → ∀ U : ℕ → ↑components, Function.Injective U →
      ∀ K : ℝ, 0 < K → ∃ᶠ j : ℕ in atTop, K*((j:ℝ)+1) < score c (U j) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp covered_null] with c h hc U inj K p
  exact fun t ↦ h (covered_of_eventual hc U inj p
    (t.mono fun _ e ↦ le_of_not_gt e))

public theorem residual_gap :
    Tendsto gridGap atTop (𝓝 (volume.real (exceptional \ covered))) := by
  rw [measureReal_def,measure_sdiff_null covered_null]
  exact gap_converges

/-- A reduction to I and a quantitative assertion on I are separate inputs. -/
public theorem gap_from_centers (I : Set ℂ)
    (reduce : volume (exceptional \ I) = 0)
    (estimate : ∀ᵐ c : ℂ ∂volume, c ∈ I → Ample c) :
    Tendsto gridGap atTop (𝓝 0) := by
  have avoid := measure_eq_zero_iff_ae_notMem.mp covered_null
  have red : ∀ᵐ c : ℂ ∂volume, c ∉ exceptional \ I := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using reduce
  have ne : ∀ᵐ c : ℂ ∂volume, c ∉ exceptional := by
    filter_upwards [avoid,red,estimate] with c a r h e
    exact r ⟨e,fun i ↦ a ⟨e.1,h i⟩⟩
  rw [gap_zero_iff]
  simpa [ae_iff] using ne

end
end MandelbrotArea.Periods
