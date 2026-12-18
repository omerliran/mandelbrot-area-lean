module

public import MandelbrotArea.RimReturnGapPowerFlatInverse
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
# Testing cubic inverse depth by roots only through the proposed depth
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

namespace Flat
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

public theorem local_floor (b : 1 ≤ B) (d : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      InfiniteReturns c → Shield c m ‖critical n c‖ B → δ*‖critical n c‖ ≤ R → m ≤ n →
      Backward.Inverse c (critical n c) (critical (n-m) c) m R →
      θ*((m:ℝ)+1)^3 < ((n:ℝ)+1)^3*‖dyn c (n+1)‖ := by
  let α := min 1 (δ/2)
  have a : 0 < α := by unfold α; positivity
  have l : α ≤ 1 := min_le_left _ _
  have r : 2*α ≤ δ := by linarith only [show α ≤ δ/2 from min_le_right _ _]
  obtain ⟨ε,e,Y⟩ := root_free b (show 0 < α/100000000 by positivity) (by linarith only [l])
  obtain ⟨θ,p,F⟩ := terminal e
  refine ⟨θ*α,mul_pos p a,?_⟩
  intro c n m R s A z i W
  have Z := norm_pos_iff.mpr (s.no_center n)
  by_contra! u
  obtain ⟨q,v,t,U⟩ := F s a l ((mul_le_mul_of_nonneg_right r Z.le).trans z) i W u
  have h : Shield c q ‖critical n c‖ B := by
    rintro w ⟨j,o,y⟩
    exact A w ⟨j,by omega,y⟩
  apply Y s v Z h (square_distance c n)
  intro w f
  have g := U w (mem_closedBall.mpr
    (by linarith only [mem_closedBall.mp f,mul_nonneg a.le (sq_nonneg ‖critical n c‖)]))
  linarith only [g,mul_le_mul_of_nonneg_right l
    (show 0 ≤ ε*‖critical n c‖^2 by positivity),show 0 ≤ ε*‖critical n c‖^2 by positivity]

public theorem root_or_hit (b : 1 ≤ B) (d : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {c : ℂ} {n m : ℕ} {R : ℝ},
      InfiniteReturns c → δ*‖critical n c‖ ≤ R → m ≤ n →
      ((n:ℝ)+1)^3*‖dyn c (n+1)‖ ≤ θ*((m:ℝ)+1)^3 →
      (∃ i ≤ m, ∃ w, (quad c)^[i] w = 0 ∧ B*dist w c < ‖critical n c‖^2) ∨
      ∃ j < m, ∃ g v, ContactsAtScale.Hit c n j R g v := by
  obtain ⟨θ,p,F⟩ := local_floor b d
  refine ⟨θ,p,?_⟩
  intro c n m R s v o w
  by_cases h : Shield c m ‖critical n c‖ B
  · have u := norm_pos_iff.mpr (s.no_center n)
    exact Or.inr (ContactsAtScale.first ((mul_pos d u).trans_le v) o
      (fun A ↦ w.not_gt (F s h v o A)))
  left
  unfold Surgery.WideFlat.Shield at h
  push Not at h
  obtain ⟨w,⟨j,l,z⟩,y⟩ := h
  exact ⟨j,l,w,z,y⟩

end Flat

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
