module

public import MandelbrotArea.RimReturnGapRigidNet
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# The weak radial interval at every late guided sample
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma narrow (s : InfiniteReturns c) (p : 0 < η) (q : η < 1)
    (u : 0 < R) : ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η → L < R := by
  have G := stretch_one p q
  have V : 1 ≤ 4*stretch (1-η)^2 := one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ G)
  filter_upwards [Retreat.shrinking s V (half_pos u)] with k C
  intro n L h
  exact ((h.earlier k le_rfl).trans (C h.shielded)).trans_lt (half_lt_self u)

public theorem weak (p : 0 < η) (q : η < 1) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, InfiniteReturns c → NoTwelve c →
      ∀ θ : ℝ, 0 < θ → ∀ᶠ k in atTop, ∀ {n : ℕ} {L : ℝ}, Guided c n k L η →
        ∃ r : ℝ, L ≤ 2*r ∧ r ≤ T*L ∧ Net c k L r θ := by
  obtain ⟨T,t,H⟩ := marked p q
  refine ⟨T,t,?_⟩
  intro c s f θ b
  have v := cost_pos t
  let ε := min 1 (θ/cost T)
  have u : 0 < ε := by unfold ε; positivity
  let A := max (2*T^2) (T/ε)
  have a : 0 < A := by unfold A; positivity
  obtain ⟨δ,d,X⟩ := f.exclude a
  filter_upwards [narrow s p q (show 0 < δ/(2*T) by positivity),
    eventually_gt_atTop 0] with k C l
  intro n L g
  obtain ⟨y,h⟩ := H s g
  obtain ⟨r,m,o,V⟩ := net s h t g l X (le_max_left _ _)
    ((lt_div_iff₀' (by positivity)).mp (C g)) u
    ((div_le_iff₀ u).mp (le_max_right _ _)) (min_le_left _ _)
  refine ⟨r,m,o,?_⟩
  intro z w
  obtain ⟨j,u,y⟩ := V z w
  exact ⟨j,u,y.mono ((le_div_iff₀' v).mp (min_le_right _ _))⟩

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
