module

public import MandelbrotArea.PrimaryLiftClip
public import MandelbrotArea.PrimaryLiftCount
public import MandelbrotArea.PrimaryLiftLabel
public import MandelbrotArea.PrimaryLiftRepresentative
public import MandelbrotArea.PrimaryLiftChange
public import MandelbrotArea.PrimaryLiftInverse
public import MandelbrotArea.PrimaryLiftSame
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Changing the push and lifting marked tails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}

/-- Any push in the central disk and any representative of the
downstairs class give the same set of primary classes upstairs. -/
public theorem Tower.realize (h : Tower b m c ψ φ s G) (p : 0 < m)
    (a : Push m c (interior (piece m c ψ φ s G 0 0)) P)
    (d : Push m c (interior (piece m c ψ φ s G 0 0)) Q)
    (w : Primary m c P γ η) (y : Same (labels m c) γ ξ) :
    ∃ ζ, Same (labels m c) η ζ ∧ projectPath c Q ζ = ξ := by
  obtain ⟨ζ,r,z⟩ := w.lift
  have x := h.change_push a d (z.symm.horizontal w.start)
  obtain ⟨β,f,u⟩ := h.representative p d (x.symm.trans (z.trans y))
  exact ⟨β,r.symm.trans f,u⟩

/-- On an endpoint interval, a push that preserves the piece in
question pulls its tail back with the correct turn count. -/
private theorem lift_end (h : Tower b m c ψ φ s G) (p : 0 < m)
    (d : Push m c (interior (piece m c ψ φ s G 0 0)) Q)
    (q : ∀ i ≤ m, ∀ j ≤ n, MapsTo Q.symm
      (piece m c ψ φ s G i j) (piece m c ψ φ s G i j))
    (e : projectPath c Q η = γ) {A : Set I} (v : IsPreconnected A) (t : I) (o : t ∈ A)
    (f : ∀ i ≤ m, γ t = (quad c)^[i] 0 →
      MapsTo γ A (piece m c ψ φ s G i (turns m i n))) (i : ℕ) (a : i ≤ m)
    (g : η t = (quad c)^[i] 0) :
    MapsTo η A (piece m c ψ φ s G i (turns m i (n+1))) := by
  have l : (i+1)%(m+1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))
  have pt : γ t = (quad c)^[(i+1)%(m+1)] 0 := by
    rw [← e]
    change Q (quad c (η t)) = _
    rw [g,h.cycle d a]
  rw [turns_step a p]
  apply Set.mapsTo_iff_image_subset.mpr
  apply h.tails a p _ (v.image _ η.continuous.continuousOn) ⟨t,o,g⟩
  rintro _ ⟨w,w',rfl⟩
  have r := q _ l _ (turns_upper l n) (f _ l pt w')
  rw [← e] at r
  change Q.symm (Q (quad c (η w))) ∈ _ at r
  rwa [Q.symm_apply_apply] at r

public theorem Tower.pull_tails (h : Tower b m c ψ φ s G) (p : 0 < m)
    (d : Push m c (interior (piece m c ψ φ s G 0 0)) Q)
    (q : ∀ i ≤ m, ∀ j ≤ n, MapsTo Q.symm
      (piece m c ψ φ s G i j) (piece m c ψ φ s G i j))
    (e : projectPath c Q η = γ)
    (t₀ : Tails m c ψ φ s G γ t u (fun i => turns m i n)) :
    Tails m c ψ φ s G η t u (fun i => turns m i (n+1)) :=
  ⟨lift_end h p d q e isPreconnected_Iic 0 (show (0:I) ≤ t from bot_le) t₀.left,
    lift_end h p d q e isPreconnected_Ici 1 (show u ≤ (1:I) from le_top) t₀.right⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
