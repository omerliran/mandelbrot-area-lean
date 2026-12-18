module

public import MandelbrotArea.RimReturnGapPowerArcCritical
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
# Early critical values meet every small connected enclosure of zero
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

@[expose] public def Early (c : ℂ) (n q : ℕ) : Set ℂ :=
  {z | ∃ j, q*(j+1) ≤ n ∧ critical j c = z}

@[expose] public def Paths (c : ℂ) (n q : ℕ) (T δ : ℝ) : Prop :=
  ∀ U : Set ℂ, IsPreconnected U → critical n c ∈ U →
    U ⊆ closedBall (critical n c) (T*‖critical n c‖) →
    (∀ y ∈ U, ∀ z ∈ Early c n q, δ*‖critical n c‖ ≤ dist y z) → (0:ℂ) ∉ solid U

public theorem obstruct (T : ℝ) (d : 0 < δ) (b : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {n q : ℕ}, 0 < ‖critical n c‖ →
      (LocalCubic.Target.Initial c n q δ ∨
        Return c (critical n c) (n/q+1) (δ*‖critical n c‖) ε) → Paths c n q T δ := by
  let α := δ/(4*100000000)
  have a : 0 < α := by unfold α; positivity
  have j : 4*α ≤ δ/100000000 := by unfold α;linarith
  obtain ⟨θ,p,H⟩ := critical_hull T a (by linarith only [j,b,d]) j
  refine ⟨θ,p,?_⟩
  intro c n q h V U w x r f t
  rcases V with ⟨i,l,v⟩|⟨k,m,u,D⟩
  · exact v.not_ge (by rw [dist_comm];exact f _ x _ ⟨i,l,rfl⟩)
  let L := Real.sqrt ‖critical n c‖
  have z : 0 < L := Real.sqrt_pos.mpr h
  have l : L^2 = ‖critical n c‖ := Real.sq_sqrt h.le
  have F : Disk c (critical n c) k L (δ/100000000) θ := by
    intro y o
    rw [l,div_mul_eq_mul_div] at o
    rw [l]
    exact (D y o).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.le b) p.le)
  apply H z F w x (by rwa [l]) _ 0 t 0 m rfl
  intro y g _ i o
  have y₀ := (Nat.mul_le_mul_right q (show i+1 ≤ n/q by omega)).trans (Nat.div_mul_le_self n q)
  rw [Nat.mul_comm] at y₀
  have A := f y g _ ⟨i,y₀,rfl⟩
  rw [dist_comm,l]
  exact (mul_le_mul_of_nonneg_right (by linarith only [j,d] : 2048*α ≤ δ) h.le).trans A

public theorem gain_paths (s : c ∈ exceptional) (u : ¬Ample c) (p : 0 < ε)
    (a : 0 < A) (v : 0 < q) (d : 0 < δ) (b : δ ≤ 1) (T : ℝ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → ε ≤ Contacts.gain c n → Paths c n q T δ := by
  obtain ⟨θ,o,H⟩ := obstruct T d b
  filter_upwards [Surgery.WideFlat.alternative s u p a v o d b] with n h
  intro y z
  exact H (norm_pos_iff.mpr (LocalSize.no_zero s.2 n)) (h y z)

public theorem weak_paths (v : 0 < q) (d : 0 < δ) (b : δ ≤ 1) (T : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting →
      ‖dyn c (n+1)‖ ≤ η → Paths c n q T δ := by
  obtain ⟨ε,e,H⟩ := obstruct T d b
  obtain ⟨C,p,F⟩ := weak_return q e
  refine ⟨δ/10000000000/C,by positivity,?_⟩
  intro c n s i
  have a := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply H a
  apply or_iff_not_imp_left.mpr
  intro r
  refine F (no_short_of_out s _) (r:=δ*‖critical n c‖/10000000000)
    (by positivity) (by linarith only [mul_le_of_le_one_left a.le b,a]) (le_of_eq (by ring))
    (by rw [dist_self,mul_zero]; positivity) (Nat.succ_pos _) (window_length n v) (Surgery.WideFlat.start r) ?_
  rw [le_div_iff₀ p] at i
  linarith only [mul_le_mul_of_nonneg_right i a.le]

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
