module

public import MandelbrotArea.RimReturnGapPowerArcPaths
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
# A chain of early orbit points spanning twice the empty target radius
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

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Arc
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

@[expose] public def Spans (c : ℂ) (n q : ℕ) (δ : ℝ) : Prop :=
  ∀ α : ℝ, δ ≤ α → α ≤ 1 → ¬LocalCubic.Target.Initial c n q α →
    ClusterPath.Crosses (Early c n q) 0 ((1-α)*‖critical n c‖)
      ((1+α)*‖critical n c‖) (δ*‖critical n c‖)

public theorem Paths.spans (Y : Paths c n q 3 (δ/4))
    (z : 0 < ‖critical n c‖) (d : 0 < δ) : Spans c n q δ := by
  intro α a b h
  rw [show (1+α)*‖critical n c‖ = 2*‖critical n c‖-(1-α)*‖critical n c‖ by ring]
  apply ClusterPath.far (mul_pos d z) (mul_nonneg (sub_nonneg.mpr b) z.le)
    (by linarith only [mul_le_mul_of_nonneg_right a z.le]) (dist_zero_right _)
  · rintro y ⟨i,e,rfl⟩
    have g : α*‖critical n c‖ ≤ dist (critical i c) (critical n c) :=
      le_of_not_gt fun r ↦ h ⟨i,e,r⟩
    linarith only [g]
  intro S _ U x J K
  apply Y _ U x J
  intro y l w t
  rw [div_mul_eq_mul_div]
  exact K _ l _ t

public theorem gain_spans (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < ε)
    (a : 0 < A) (v : 0 < q) (d : 0 < δ) (b : δ ≤ 1) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Spans c n q δ := by
  filter_upwards [gain_paths s u p a v (show 0 < δ/4 by positivity)
    (by linarith only [b]) 3] with n h
  intro y z
  exact (h y z).spans (norm_pos_iff.mpr (LocalSize.no_zero s.2 n)) d

public theorem weak_spans (v : 0 < q) (d : 0 < δ) (b : δ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ η → Spans c n q δ := by
  obtain ⟨η,e,H⟩ := weak_paths v (show 0 < δ/4 by positivity) (by linarith only [b]) 3
  exact ⟨η,e,fun s h ↦ (H s h).spans (norm_pos_iff.mpr (LocalSize.no_zero s _)) d⟩

public theorem spans_coverage (s : c ∈ exceptional) (p : 0 < ε)
    (a : 0 < A) (v : 0 < q) (d : 0 < δ) (b : δ ≤ 1)
    (h : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ε ≤ Contacts.gain c n ∧ ¬Spans c n q δ) :
    Ample c := by
  by_contra u
  obtain ⟨n,⟨w,r,k⟩,J⟩ := (h.and_eventually (gain_spans s u p a v d b)).exists
  exact k (J w r)

end Arc

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
