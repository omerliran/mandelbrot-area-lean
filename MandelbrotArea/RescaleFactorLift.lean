module

public import MandelbrotArea.RescaleFactorTerminal
public import MandelbrotArea.Residual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Choosing a precritical point continuously on a filled compact set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public lemma lift (d : Continuous f) (l : ∀ x, ∀ i < n, critical i (f x) ≠ 0)
    (e : (quad (f c))^[n] z = 0) :
    ∃ Y : ℂ → ℂ, Continuous Y ∧ Y c = z ∧ ∀ x, (quad (f x))^[n] (Y x) = 0 := by
  induction n generalizing z with
  | zero => exact ⟨fun _ ↦ 0,continuous_const,e.symm,fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨Z,g,a,h⟩ := ih (fun x i j ↦ l x i (j.trans (Nat.lt_succ_self n)))
      (z:=quad (f c) z) e
    let F : C(ℂ,ℂ) := ⟨fun x ↦ Z x - f x,g.sub d⟩
    have u : z^2 = F c := by
      change z^2 = Z c - f c
      rw [a,quad,add_sub_cancel_right]
    have v (x : ℂ) : F x ≠ 0 := by
      apply sub_ne_zero.mpr
      intro r
      apply l x n (Nat.lt_succ_self _)
      rw [critical_eq]
      have W := h x
      rwa [show Z x = f x from r] at W
    obtain ⟨G,⟨j,k⟩,_⟩ := (isCoveringMapOn_npow 2 (𝕜:=ℂ) (by norm_num)
      ).existsUnique_continuousMap_lifts F (a₀:=c) (e₀:=z) u v
    refine ⟨G,G.continuous,j,fun x ↦ ?_⟩
    have m : G x ^ 2 = Z x - f x := congrFun k x
    rw [iterate_succ_apply,quad,m,sub_add_cancel]
    exact h x

public theorem choose (k : IsCompact S) (o : c ∈ solid S)
    (l : ∀ x ∈ solid S, ∀ i < n, critical i x ≠ 0)
    (e : (quad c)^[n] z = 0) :
    ∃ Y : ℂ → ℂ, Continuous Y ∧ Y c = z ∧ ∀ x ∈ solid S, (quad x)^[n] (Y x) = 0 := by
  let A := {x : ℂ | ∃ i < n, critical i x = 0}
  have a : A.Finite := by
    apply ((finite_Iio n).biUnion
      (fun i _ ↦ collision_finite (show i+1 ≠ 0 by omega))).subset
    rintro x ⟨i,j,t⟩
    apply mem_iUnion₂.mpr
    refine ⟨i,j,?_⟩
    change critical (i+1) x = critical 0 x
    simp [critical,t]
  have r : solid (solid S) ⊆ solid S :=
    fun _ q F t C l w ↦ q F t C l (fun _ x ↦ x F t C l w)
  have j : Disjoint (solid S) A := by
    rw [disjoint_left]
    rintro x u ⟨i,t,g⟩
    exact l x u i t g
  obtain ⟨f,d,U,V,_⟩ := Envelope.avoid (Envelope.compact k) r a j
  obtain ⟨Y,b,i,h⟩ := lift (c:=c) (n:=n) (z:=z) d
    (fun x j a t ↦ V x ⟨j,a,t⟩) (by rwa [U _ o])
  exact ⟨Y,b,i,fun x j ↦ by simpa only [U x j] using h x⟩

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
