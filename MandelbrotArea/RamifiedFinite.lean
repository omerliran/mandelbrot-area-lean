module

public import MandelbrotArea.RamifiedThick
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Finite orbit separation near a nonrepeating parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

variable {η : ℝ} {N : ℕ}

public structure Initial (c : ℂ) (N : ℕ) (η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  nz : ∀ {x z : ℂ}, dist x c < 3*η → dist z x < η →
    ∀ i ≤ N, η < ‖(quad x)^[i] z‖
  apart : ∀ {x y z : ℂ}, dist x c < 3*η → dist y c < 3*η → dist z x < η →
    ∀ j ≤ N, ∀ i < j, η < dist ((quad x)^[j] z) (critical i y)

private abbrev Params := ℂ × ℂ × ℂ × ℝ

private def start (c : ℂ) : Params := (c,c,c,0)

private def stepAt (n : ℕ) (t : Params) := (quad t.1)^[n] t.2.1

private lemma continuous_step (n : ℕ) : Continuous (stepAt n) := by
  induction n with
  | zero => exact continuous_snd.fst
  | succ n h =>
    have e : stepAt (n+1) = fun t ↦ (stepAt n t)^2 + t.1 := by
      funext t
      rw [stepAt,iterate_succ_apply',quad]; rfl
    rw [e]
    exact (h.pow 2).add continuous_fst

public theorem initial (s : InfiniteReturns c) (N : ℕ) :
    ∃ η, Initial c N η := by
  have p : ∀ᶠ t in 𝓝 (start c), ∀ j ∈ Iic N,
      t.2.2.2 < ‖stepAt j t‖ ∧
      ∀ i ∈ Iio j, t.2.2.2 < dist (stepAt j t) (critical i t.2.2.1) := by
    refine (eventually_all_finite (finite_Iic N)).mpr fun j _ ↦ ?_
    have h : Continuous (fun t : Params ↦ t.2.2.2) := continuous_snd.snd.snd
    apply Eventually.and
    · apply (isOpen_lt h (continuous_step j).norm).eventually_mem
      change 0 < ‖(quad c)^[j] c‖
      rw [← critical_eq]
      exact norm_pos_iff.mpr (s.no_center j)
    refine (eventually_all_finite (finite_Iio j)).mpr fun i l ↦ ?_
    apply (isOpen_lt h ((continuous_step j).dist
      ((critical_entire i).continuous.comp continuous_snd.snd.fst))).eventually_mem
    change 0 < dist ((quad c)^[j] c) (critical i c)
    rw [← critical_eq]
    exact dist_pos.mpr (Visits.different s l).symm
  obtain ⟨r,d,k⟩ := Metric.mem_nhds_iff.mp p
  let η := min (r/5) 1
  have l : 0 < η := lt_min (by positivity) one_pos
  have u : η ≤ r/5 := min_le_left _ _
  have b {x y z : ℂ} (hx : dist x c < 3*η) (hy : dist y c < 3*η) (hz : dist z x < η) :
      (x,z,y,η) ∈ ball (start c) r := by
    simp only [mem_ball,start,Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_of_nonneg l.le]
    exact ⟨by linarith,by linarith only [hx,u,hz,d,dist_triangle z x c],by linarith,by linarith⟩
  exact ⟨η,l,min_le_right _ _,fun hx hz i q ↦ (k (b hx hx hz) i q).1,
    fun hx hy hz j q i w ↦ (k (b hx hy hz) j q).2 i w⟩

public lemma Initial.quiet (h : Initial c N η) (l : dist x c < 3*η) (o : ‖z‖ < η)
    (k : i < j) (m : j ≤ i + N + 1) (v : (quad x)^[i] w = z) :
    η < ‖(quad x)^[j] w‖ := by
  have d : dist (quad x z) x < η := by
    rw [dist_comm,offset_sq]
    rw [sq]
    exact (mul_le_of_le_one_right (norm_nonneg z) (o.le.trans h.small)).trans_lt o
  have a := h.nz l d (j-i-1) (by omega)
  rwa [← v,← iterate_succ_apply' (quad x) i w,← iterate_add_apply,show j-i-1+(i+1)=j by omega] at a

end
end MandelbrotArea.Periods.Ramified
