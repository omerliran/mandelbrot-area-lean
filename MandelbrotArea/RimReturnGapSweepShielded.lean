module

public import MandelbrotArea.RimReturnGapSweepSparse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# A missing interval of weak derivative distances at every shielded return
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

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

public theorem shielded (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ d ε : ℝ, 0 < d ∧ 0 < ε ∧
      ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
        ∃ z ∈ Icc (T+d) (2*T), ∀ j ≤ n,
          (z-d)*‖critical n c‖ < dist (critical j c) (critical n c) →
          dist (critical j c) (critical n c) ≤ z*‖critical n c‖ →
            ε ≤ ‖critical n c‖*‖dyn c j‖ := by
  obtain ⟨α,p,w,H⟩ := base b
  have s := one_pos.trans_le t
  let K := 1+2*T
  have a : 1 ≤ K := by unfold K;linarith only [s]
  have k := one_pos.trans_le a
  obtain ⟨θ,u,_,V⟩ := sparse (show 1 ≤ K/α from (one_le_div p).mpr (w.trans a))
    (show 0 < T/(2*α) by positivity)
  let d := min (T/2) (θ*α)
  have D : 0 < d := by unfold d; positivity
  have y : d ≤ T/2 := min_le_left _ _
  have l : d ≤ θ*α := min_le_right _ _
  refine ⟨d,θ/(2*K),D,by positivity,?_⟩
  intro c n S h
  let r := ‖critical n c‖
  have e : 0 < r := norm_pos_iff.mpr (S.no_center n)
  obtain ⟨i,m,G⟩ := V (H S.exceptional_mem.2 h) S _ (distance_test (critical n c)) (T/α)
  let z := T+i*(T/2)
  have Z : z ∈ Icc (T+d) (2*T) := by
    unfold z
    constructor <;> linarith only [y,mul_le_mul_of_nonneg_right m.1 s.le,
      mul_le_mul_of_nonneg_right m.2 s.le]
  refine ⟨z,Z,?_⟩
  intro j L x o
  by_contra! U
  have P : ‖critical j c‖ ≤ K*r := by
    have g := dist_triangle (critical j c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at g
    change dist _ _ ≤ z*r at o
    change _ ≤ _ + r at g
    unfold K
    linarith only [o,g,mul_le_mul_of_nonneg_right Z.2 e.le]
  have Q : ‖dyn c (j+1)‖ ≤ θ := by
    rw [critical_step]
    rw [lt_div_iff₀' (by positivity)] at U
    linarith only [U,mul_le_mul_of_nonneg_right P (norm_nonneg (dyn c j))]
  have A := G j L (P.trans_eq (show K*r = K/α*(α*r) by field_simp)) Q
  have f : (T/α+i*(T/(2*α)))*(α*r) = z*r := by unfold z;field_simp
  change θ*(α*r) < |dist (critical j c) (critical n c)-(T/α+i*(T/(2*α)))*(α*r)| at A
  rw [f] at A
  apply A.not_ge
  apply abs_le.mpr
  constructor <;> linarith only [x,o,mul_le_mul_of_nonneg_right l e.le,mul_pos D e]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
