module

public import MandelbrotArea.SurgeryLastDiskLarge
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
# Preserving a root-free disk when the initial point changes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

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

@[expose] public def charge : ℝ := Punctures.cost 2 width

public lemma charge_one : 1 ≤ charge := cost_one width_one _

public lemma Clear.transfer (h : Clear c n r)
    (p : dist x c ≤ r^2) (q : dist w c ≤ 33*r^2)
    (i₀ : j+1+m < n) (u : (quad c)^[m] y = 0)
    (v : charge*sqsize c w j < dist y c) :
    width*‖(quad c)^[j] x‖^2 < dist y c := by
  have e := sq_pos_of_pos h.pos
  have H : Core c (128*r^2) (64*r^2) (64*r^2) 2 :=
    ⟨by positivity,by linarith only [e],by linarith only [e]⟩
  have b : y ≠ c := by
    rintro rfl
    exact h.strict (by omega : m < n) (by rw [dist_self];positivity) u
  have J := Rescaling.carry_orbit (f:=fun _ ↦ c) (g:=id) (Y:=fun _ ↦ y) H
    (mem_closedBall.mpr (show dist x c ≤ 64*r^2 by linarith only [e,p]))
    (mem_closedBall.mpr (show dist w c ≤ 64*r^2 by linarith only [e,q]))
    width_one analyticOnNhd_const analyticOnNhd_id analyticOnNhd_const
    (fun z l _ i ↦ h.strict i (by linarith only [mem_ball.mp l,e] : dist z c ≤ 1000*r^2))
    (fun _ _ ↦ b) (fun _ _ ↦ u) i₀
  exact lt_of_not_ge fun d ↦ v.not_ge (J.lower d)

public lemma next_clear (h : Clear c n r)
    (p : dist x c ≤ r^2) (q : dist w c ≤ 33*r^2)
    (W : Window c n w v U₀ R (1/192))
    (m : 4*π < R) (l : 2*(Real.log charge+π) < R)
    (g : j+1+k = n) (z : Rescaling.slope U₀ j = 1) :
    Clear c k ‖(quad c)^[j] x‖ := by
  have t : j < n := by omega
  refine ⟨norm_pos_iff.mpr (h.strict t (by linarith only [p,sq_nonneg r] : dist x c ≤ 1000*r^2)),?_⟩
  intro i a y e
  have b : j+1+i < n := by omega
  exact h.transfer p q b e (W.end_free t z (by norm_num) charge_one m l b e)

end LastDisk

end
end MandelbrotArea.Periods.Surgery
