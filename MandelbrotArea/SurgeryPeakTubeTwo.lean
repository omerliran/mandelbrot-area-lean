module

public import MandelbrotArea.SurgeryPeakTubeCenter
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
# Keeping the peak index in the last pair of branch intervals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public theorem two (h : Window c n w v U₀ R ε) (s : c ∈ exceptional)
    (z : (quad c)^[n] w = 0) (b : 100000 ≤ B) (a : 192*ε ≤ 1)
    (k : 10^9*Real.log B < R) (m : 6*Real.log (2*B^2)+36*π < R)
    (o : ∀ x ∈ zeros c n, dist w c ≤ K*dist x c)
    (f : 2*K+1 ≤ (2*B^2)^2) : ∃ i j l, Two c w n B i j l ∧ Rescaling.slope U₀ j = 1 := by
  have b' : 144 ≤ 2*B^2 := by nlinarith only [b]
  obtain ⟨i,j,p,h'⟩ := h.finish_at (fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩)) b' a m o f
  obtain ⟨l,u⟩ := Nat.exists_eq_add_of_le h'.stop
  have d := h.peak_size s z h'.stop p (by linarith only [a,h.error])
    (by linarith only [b] : 1 ≤ B) k
  have g : 1 ≤ 2*B^2 := by linarith only [b']
  have t := Real.log_nonneg g
  have v : 4*π < R := by linarith only [m,t,Real.pi_pos]
  have w' : 2*(Real.log (2*B^2) + π) < R := by linarith only [m,t,Real.pi_pos]
  have y : 64*ε ≤ 1 := by linarith only [a,h.error]
  refine ⟨i,j,l,⟨z,b,u.symm,terminal_positive s z u.symm b d,h',?_,?_,d⟩,p⟩
  · exact h'.shorter b' z u.symm (h.tail_disk h'.stop p y g v w' u.symm.le)
  exact h.tail_branch z h'.stop p y (by linarith only [b]) v w' u.symm

public theorem long_two (s : c ∈ exceptional) (b : 100000 ≤ B)
    (u : 2*K+1 ≤ (2*B^2)^2) (z : (quad c)^[n] w = 0)
    (o : ∀ y ∈ zeros c n, dist w c ≤ K*dist y c)
    (h : Window c n w v U₀ (Rescaling.width (lengthScale B)) (1/192)) :
    ∃ i j l, Two c w n B i j l ∧ Rescaling.slope U₀ j = 1 := by
  have g : 2*B^2 ≤ lengthScale B := le_add_of_nonneg_right (Real.exp_pos _).le
  have d : 1 ≤ 2*B^2 := by nlinarith only [b]
  have m : 6*Real.log (2*B^2)+36*π < Rescaling.width (lengthScale B) := by
    unfold Rescaling.width
    linarith only [Real.log_le_log (zero_lt_one.trans_le d) g]
  have k : 10^9*Real.log B < Rescaling.width (lengthScale B) := by
    have e := Real.log_le_log (Real.exp_pos (10^9*Real.log B))
      (show Real.exp (10^9*Real.log B) ≤ lengthScale B from le_add_of_nonneg_left
        (by positivity))
    rw [Real.log_exp] at e
    unfold Rescaling.width
    linarith only [e,Real.log_nonneg (d.trans g),Real.pi_pos]
  exact two h s z b (by norm_num) k m o u

end PeakTube

end
end MandelbrotArea.Periods.Surgery
