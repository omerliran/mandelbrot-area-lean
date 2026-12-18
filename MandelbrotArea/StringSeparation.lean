module

public import MandelbrotArea.OriginCoverage
public import MandelbrotArea.CutArea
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separation along any finite string of univalent disks

Each disk image avoids all later centers, even if it meets a later
disk image. Inverting at the missing final center preserves this.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

public structure Separated (I : Finset ℕ) (G : ℕ → ℂ → ℂ) : Prop where
  hol : ∀ i ∈ I, AnalyticOnNhd ℂ (G i) disk
  inj : ∀ i ∈ I, InjOn (G i) disk
  misses : ∀ i ∈ I, 0 ∉ G i '' disk
  later : ∀ i ∈ I, ∀ j ∈ I, i < j → G j 0 ∉ G i '' disk

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public lemma iterate {w : ℂ} (b : w ∈ disk) (l : i+k ≤ n) :
    G (i+k) w = (quad c)^[k] (G i w) := by
  rw [h.identity l b,h.identity (show i ≤ n by omega) b,add_comm,iterate_add_apply]

public lemma avoids (l : i < j) (b : j ≤ n) : G j 0 ∉ G i '' disk := by
  rintro ⟨w,m,e⟩
  have a : (quad c)^[n-j+i] (G 0 w) = 0 := by
    rw [iterate_add_apply,← h.identity (l.le.trans b) m,e,
      ← h.iterate Charts.center_mem (show j+(n-j) ≤ n by omega),
      Nat.add_sub_of_le b,h.final]
  have d := precritical_zero (show n-j+i < n by omega) a
  have v : G n =ᶠ[𝓝 w] (quad c)^[n] ∘ G 0 := by
    filter_upwards [isOpen_ball.eventually_mem m] with x hx using h.identity le_rfl hx
  apply (h.inj n le_rfl).deriv_ne_zero isOpen_ball m (h.hol _ le_rfl _ m)
  rw [v.deriv_eq,deriv_comp _ (state c (G 0 w) n).2.differentiableAt
    (h.hol 0 (Nat.zero_le _) _ m).differentiableAt,(state c (G 0 w) n).2.deriv,d,zero_mul]

public lemma separated (v : ∀ i ∈ I, i < n) : Separated I G :=
  ⟨fun i l ↦ h.hol _ (v i l).le,fun i l ↦ h.inj _ (v i l).le,
    fun i l ↦ h.final ▸ h.avoids (v i l) le_rfl,fun _ _ j m u ↦ h.avoids u (v j m).le⟩

end StringOfDisks

namespace Separated

variable (d : Separated I G)
include d

public lemma smaller (u : J ⊆ I) : Separated J G :=
  ⟨fun _ m ↦ d.hol _ (u m),fun _ m ↦ d.inj _ (u m),fun _ m ↦ d.misses _ (u m),
    fun _ m _ p ↦ d.later _ (u m) _ (u p)⟩

public lemma at_ne (l : i ∈ I) (m : w ∈ disk) : G i w ≠ 0 :=
  fun e ↦ d.misses i l ⟨w,m,e⟩

public lemma invert : Separated I (fun i ↦ (G i)⁻¹) := by
  refine ⟨fun _ l _ m ↦ (d.hol _ l _ m).inv (d.at_ne l m),
    fun _ l _ b _ e h ↦ d.inj _ l b e (inv_injective h),?_,?_⟩
  · rintro i l ⟨w,m,h⟩
    exact inv_ne_zero (d.at_ne l m) h
  · rintro i l j e u ⟨w,m,h⟩
    exact d.later i l j e u ⟨w,m,inv_injective h⟩

public lemma inv_scale (l : i ∈ I) :
    scale (fun j ↦ (G j)⁻¹) i = scale G i / ‖G i 0‖^2 := by
  rw [scale,scale,deriv_inv'' (d.hol _ l _ Charts.center_mem).differentiableAt
    (d.at_ne l Charts.center_mem),norm_div,norm_neg,norm_pow]

public lemma bound (l : i ∈ I) : scale G i ≤ 4*‖G i 0‖ := by
  by_contra! e
  apply d.misses i l
  apply koebe_quarter (d.hol _ l) (d.inj _ l)
  rw [mem_ball,dist_zero_left]
  unfold scale at e
  linarith

public lemma gap (l : i ∈ I) (m : j ∈ I) (u : i < j) :
    scale G i ≤ 4*dist (G i 0) (G j 0) := by
  by_contra! e
  apply d.later i l j m u
  apply koebe_quarter (d.hol _ l) (d.inj _ l)
  rw [mem_ball,dist_comm]
  unfold scale at e
  linarith

end Separated

end
end MandelbrotArea.Rigidity.Moving
