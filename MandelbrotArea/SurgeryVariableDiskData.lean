module

public import MandelbrotArea.SurgeryGainLagReturn
public import MandelbrotArea.SurgeryWideFlatExclude
public import MandelbrotArea.RimReturnGapSweepStrong
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Variable radii from a common inverse disk for the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace VariableDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}
open Cascade
open Gap.RigidReturn.Sweep

@[expose] public def rAt (c : ℂ) (i : ℕ) (d : ℝ) := d/(4*‖dyn c i‖)

@[expose] public def Close (c x : ℂ) (q i : ℕ) (d : ℝ) :=
  dist ((quad c)^[q-i] x) c*‖dyn c i‖ ≤ d/128

public lemma reduce (h : Wide c q d) (w : r ≤ d) : Wide c q r := by
  intro i j l
  linarith only [h i j l,w]

public lemma slope_pos (h : Wide c q d) (e : 0 < d) (a : i ≤ q) :
    0 < ‖dyn c i‖ := by
  obtain ⟨g,G,u⟩ := Cascade.family e h i a
  have X := G.slope Charts.center_mem
  rw [u] at X
  exact pos_of_mul_pos_left (e.trans_eq X.symm) (norm_nonneg _)

public lemma inj (h : Wide c q d) (e : 0 < d) (a : i ≤ q) :
    InjOn ((quad c)^[i]) (ball c (rAt c i d)) := by
  apply Cascade.image_disk _ (Cascade.family e h i a)
  rw [(state c c i).2.deriv]
  change 4*rAt c i d*‖dyn c i‖ ≤ d
  have p := slope_pos h e a
  unfold rAt
  exact le_of_eq (by field_simp)

public lemma prior (h : Wide c q d) (e : 0 < d) (a : i ≤ q) (l : j ≤ i) :
    InjOn ((quad c)^[j]) (ball c (rAt c i d)) := by
  intro x u y t r
  apply inj h e a u t
  rw [← Nat.sub_add_cancel l,iterate_add_apply,iterate_add_apply,r]

public lemma free (h : Wide c q d) (e : 0 < d) (a : i ≤ q) (l : j < i)
    (t : x ∈ ball c (rAt c i d)) : (quad c)^[j] x ≠ 0 := by
  intro v
  have X := (inj h e a).deriv_ne_zero isOpen_ball t (iterate_entire c i x (mem_univ _))
  rw [(state _ _ _).2.deriv,Rigidity.precritical_zero l v] at X
  exact X rfl

end VariableDisk

end
end MandelbrotArea.Periods.Surgery
