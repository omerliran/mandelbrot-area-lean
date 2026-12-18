module

public import MandelbrotArea.SolidIntersections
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
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An obstruction to a proper forward trapping set

Take a compact forward invariant part D of a connected set K.
If some iterate moves D into its relative interior, a uniform
lifting property on D forces D to be empty or equal to K.
Indeed the intersection of its successive images is relatively open.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

@[expose] public def Lifts (f : ℂ → ℂ) (K : Set ℂ) (y : ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[K] y, ∀ n : ℕ, ∀ x ∈ K, f^[n] x = y →
    ∃ z ∈ K, f^[n] z = b ∧ dist z x < ε

public theorem invariant (k : IsCompact D) (s : D ⊆ K) (h : MapsTo f D D)
    (o : IsOpen W) (i : f^[m] '' D ⊆ W) (u : K ∩ W ⊆ D)
    (v : Continuous f) (l : ∀ y ∈ D, Lifts f K y)
    (p : IsPreconnected K) (e : D.Nonempty) : K ⊆ D := by
  let T (n : ℕ) := f^[n] '' D
  have t (n) : T (n+1) ⊆ T n := by
    rintro _ ⟨x,a,rfl⟩
    exact ⟨f x,h a,(iterate_succ_apply f n x).symm⟩
  have c (n) : IsCompact (T n) := k.image (v.iterate _)
  let Y := ⋂ n, T n
  have d : Y ⊆ D := by
    simpa only [T,iterate_zero,image_id] using iInter_subset T 0
  obtain ⟨z,g⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T t (fun n ↦ e.image (f^[n])) (c 0) (fun n ↦ (c n).isClosed)
  obtain ⟨r,a,b⟩ := (c m).exists_thickening_subset_open o i
  have fwd (y : ℂ) (j : y ∈ Y) : ∀ᶠ x in 𝓝[K] y, x ∈ Y := by
    filter_upwards [l _ (d j) r a] with x w
    apply mem_iInter.mpr
    intro n
    obtain ⟨z,p,t⟩ := mem_iInter.mp j (n+m)
    rw [iterate_add_apply] at t
    have q := h.iterate m p
    obtain ⟨x',c,e,y⟩ := w n _ (s q) t
    exact ⟨_,u ⟨c,b (mem_thickening_iff.mpr ⟨_,⟨z,p,rfl⟩,y⟩)⟩,e⟩
  have r (x : ℂ) (_ : x ∈ K) :
      ∀ᶠ y in 𝓝[K] x, (x ∈ Y → y ∈ Y) ∧ (y ∈ Y → x ∈ Y) := by
    by_cases w : x ∈ Y
    · filter_upwards [fwd _ w] with y i using ⟨fun _ ↦ i,fun _ ↦ w⟩
    have q : IsClosed Y := isClosed_iInter fun n ↦ (c n).isClosed
    filter_upwards [mem_nhdsWithin_of_mem_nhds (q.isOpen_compl.mem_nhds w)]
      with y i using ⟨fun a ↦ (w a).elim,fun a ↦ (i a).elim⟩
  exact fun x hx ↦ d (p.induction₂' (fun x y ↦ x ∈ Y → y ∈ Y) r
    (fun _ _ _ _ _ _ i j ↦ j ∘ i) (s (d g)) hx g)

end
end MandelbrotArea.Periods.Renorm.Envelope
