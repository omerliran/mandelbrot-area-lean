module

public import MandelbrotArea.RimReturnGapPowerDiaColumn
public import MandelbrotArea.RimReturnGapPowerDiaMarked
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
# Uniform repeated branch at weak visits with no gain assumption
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

namespace Diameter
open Contact
variable {N : ℕ}

public theorem common (b : 1 ≤ B) :
    ∃ δ θ A : ℝ, 0 < δ ∧ 0 < θ ∧ 1 ≤ A ∧ ∀ (q N : ℕ) (ε : ℝ), 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {n : ℕ}, InfiniteReturns c → Shielded c n B →
      ‖dyn c (n+1)‖ ≤ η →
      ∃ R : ℝ, 2*‖critical n c‖ ≤ R ∧ R ≤ A*‖critical n c‖ ∧
        ∃ m : ℕ, θ < ‖dyn c (m+1)‖ ∧ ∃ g, Window c 0 m m R δ g ∧
          ∃ U : Finset ℕ, N < U.card ∧ Repeated c n n q ε U ∧
          ∀ i ∈ U, Window c 0 i m R δ g ∧ q*(m+1) < i+1 ∧
            ∃ a : ℕ, a+m+1=i ∧ ReturnPair c n i a A ∧ ‖dyn c (a+1)‖ ≤ ε := by
  obtain ⟨T,δ,θ,K,M,t,d,y,u,F⟩ := family b (le_refl 1) (by norm_num : (1:ℝ) ≤ 2)
  let A := max K (2*T)
  have a : K ≤ A := le_max_left _ _
  have k := one_pos.trans_le u
  refine ⟨δ,θ,A,d,y,u.trans a,?_⟩
  intro q N ε p
  let ι := min (min 1 θ) (min (ε/K) (θ/((q:ℝ)^3+1)))
  have o : 0 < ι := by unfold ι;positivity
  have l : ι ≤ min 1 θ := min_le_left _ _
  have r : ι ≤ min (ε/K) (θ/((q:ℝ)^3+1)) := min_le_right _ _
  have X : ι ≤ ε/K := r.trans (min_le_left _ _)
  have Y : ι ≤ ε := X.trans (div_le_self p.le u)
  have V : ι ≤ θ/((q:ℝ)^3+1) := r.trans (min_le_right _ _)
  obtain ⟨η,w,G⟩ := repeat_visits b (le_refl 1) o q (M*N+1)
  refine ⟨η,w,?_⟩
  intro c n s h e
  obtain ⟨R,I,H,L,D,W⟩ := F (j:=n) s h (by rw [one_mul])
  obtain ⟨J,f,P⟩ := G s h le_rfl (by rw [one_mul]) e
  obtain ⟨m,z,g,Q,U,j,S,Z⟩ := same_depth W P
    (l.trans (min_le_left _ _)) (l.trans (min_le_right _ _))
    (show I.card*N < J.card by rw [f];exact Nat.lt_succ_of_le (Nat.mul_le_mul_right N D))
  refine ⟨R,(mul_le_mul_of_nonneg_right t.le (norm_nonneg _)).trans H,
    L.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    m,(W.selected _ z).2.1,g,Q,U,j,⟨?_,S.spaced⟩,?_⟩
  · intro i o
    obtain ⟨L,w,v⟩ := S.bound i o
    exact ⟨L,w.trans Y,v.trans (mul_le_mul_of_nonneg_right Y (norm_nonneg _))⟩
  intro i o
  obtain ⟨g₀,C,x,e₀,U₀⟩ := Z i o
  have B := (S.bound i o).2.1
  refine ⟨g₀,fraction (θ:=θ) ?_ C,x,e₀,U₀.mono a,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp (B.trans V),norm_nonneg (dyn c (i+1))]
  linarith only [U₀.back,(le_div_iff₀ k).mp (B.trans X)]

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
