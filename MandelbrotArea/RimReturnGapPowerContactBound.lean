module

public import MandelbrotArea.RimReturnGapPowerContactLift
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
# Packing the carried positions at the weighted minimum using the actual contact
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public lemma Lift.compare (h : Lift c n m g G r) (s : InfiniteReturns c)
    (b : Carried c G (m+1) i) (a : Carried c G (m+1) j)
    (w : ‖dyn c i‖ ≤ 16*‖dyn c j‖) :
    ‖dyn c (i-1)‖ ≤ 64*‖dyn c (j-1)‖ := by
  have e := b.1
  have y := a.1
  conv_lhs at w =>
    rw [← Nat.sub_add_cancel (show 1 ≤ i by omega),dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  conv_rhs at w =>
    rw [← Nat.sub_add_cancel (show 1 ≤ j by omega),dyn_succ,norm_mul,norm_mul,Complex.norm_two]
  have u : ‖critical (j-1) c‖ ≤ 4*‖critical (i-1) c‖ := by
    linarith only [(h.carries b).2.2,(h.carries a).2.1]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (s.no_center (i-1)))
  linarith only [w,mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c (j-1)))]

public theorem bounded (d : 0 < δ) :
    ∃ N : ℕ, ∀ {c x : ℂ} {n m k l : ℕ} {L R r K T ρ : ℝ} {g G : ℂ → ℂ},
      Protected c n m R δ g → Lift c n m g G r →
      Record c x G k (m+1) l L r K T ρ → Record.Controlled c G (m+1) l K L N := by
  obtain ⟨N,Y⟩ := count d
  refine ⟨N,?_⟩
  intro c x n m k l L R r K T ρ g G h D M I b W
  obtain ⟨a,u,A⟩ := Finset.exists_min_image I id b
  let t := fun i : I ↦ i.val-1
  have z : Injective t := by
    intro i j e
    have y := (W _ i.property).site.1
    have q := (W _ j.property).site.1
    unfold t at e
    exact Subtype.ext (by omega)
  rw [← Fintype.card_coe]
  apply Y (l:=a-1) M.returns h z
  intro i
  have H := W _ i.property
  have P := W a u
  have L₀ : a ≤ i.val := A _ i.property
  have Q := H.early
  have U := P.late
  refine ⟨Nat.sub_le_sub_right L₀ 1,by unfold t;omega,(D.carries H.site).1,
    D.compare M.returns H.site P.site ?_,D.compare M.returns P.site H.site ?_⟩
  · linarith only [M.upper H,M.lower P]
  linarith only [M.upper P,M.lower H]

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
