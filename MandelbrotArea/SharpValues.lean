module

public import MandelbrotArea.SharpEntire
public import MandelbrotArea.Moments
public import MandelbrotArea.Lambert
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Sharp constants for the unweighted sum and the grid gap
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}

open MeasureTheory Periods

public theorem sup_eq (h : Below f S) (d : S < 128) (p : MapsRows f) :
    (⨆ t, path p t) = S := by
  have v : IsLUB (range (path p)) S := by
    constructor
    · rintro _ ⟨t,rfl⟩
      exact bound h p _ (fun i ↦ sq_nonneg _) _
    intro b l
    exact (path_lub h d p 0).2 (fun _ k ↦ l (image_subset_range _ _ k))
  exact v.csSup_eq (range_nonempty _)

public lemma M_upper : volume.real M ≤ 36 := by linarith [out_lower]

public lemma double_upper : 2 * volume.real attracting < 128 := by
  have v : volume.real attracting ≤ volume.real M := measureReal_mono all_subset Interior.finite_M
  linarith [M_upper]

public lemma F_upper : F 1 < 128 := by
  have h : 0 ≤ volume.real M := measureReal_nonneg
  rw [area_endpoint] at h
  linarith [nonneg_of_mul_nonneg_right h Real.pi_pos]

@[expose] public def programUnion : MapsRows (fun n ↦ countIn n + countOut n) :=
  fun x ↦ (programIn x).add (programOut x)

public lemma certified_union :
    Below (fun n ↦ countIn n + countOut n) (36-volume.real exceptional) := by
  have h := certified_in.add certified_out
  have e : volume.real attracting + (36-volume.real M) = 36-volume.real exceptional := by
    rw [attracting,← Grid.sum_area,period_sum.tsum_eq]
    ring
  rwa [e] at h

@[expose] public def radial := path programDouble
@[expose] public def exterior := path programF
@[expose] public def both := path (f := fun n ↦ countIn n + countOut n) programUnion

public theorem finite : Expr 2 radial ∧ Expr 2 exterior ∧ Expr 2 both :=
  ⟨syntax_path _,syntax_path _,syntax_path (f := fun n ↦ countIn n + countOut n) programUnion⟩

public theorem upper : (⨆ t, radial t) = 2 * volume.real attracting :=
  sup_eq certified_double double_upper _

public theorem unweighted :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -((⨆ t, radial t : ℝ):ℂ) := by
  have v := moment_zero
  simp only [moment,pow_zero,one_mul] at v
  rw [v,upper]
  push_cast
  ring

public theorem layers : (∑' q, volume.real (layer q)) = (⨆ t, radial t)/2 := by
  rw [upper,attracting,Grid.sum_area]
  ring

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 ((⨆ t, radial t)/2)) := by
  rw [← layers]
  exact lambert_endpoint

public theorem endpoint : F 1 = ⨆ t, exterior t := (sup_eq certified_F F_upper _).symm

public theorem area : volume.real M = π * (1 - ⨆ t, exterior t) := by
  rw [← endpoint,area_endpoint]

public theorem remainder : volume.real exceptional = 36 - ⨆ t, both t := by
  have v : 36-volume.real exceptional < 128 :=
    by linarith [show 0 ≤ volume.real exceptional from measureReal_nonneg]
  rw [both,sup_eq certified_union v,sub_sub_cancel]

public theorem null_iff : volume exceptional = 0 ↔ (⨆ t, both t) = 36 := by
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset
    (show exceptional ⊆ M from sdiff_subset) Interior.finite_M),remainder,sub_eq_zero,eq_comm]

end
end MandelbrotArea.Sharp
