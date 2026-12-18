module

public import MandelbrotArea.RimReturnGapPowerDiaFork
public import MandelbrotArea.RimReturnGapSweepHole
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
# Choosing one centered return disk for every visit at a shielded scale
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

public structure Field (c : ℂ) (k : ℕ) (T R δ : ℝ) : Prop where
  pos : 0 < R
  margin : 0 < δ
  cap : δ ≤ 1
  lower : T*‖critical k c‖ ≤ R
  upper : R ≤ 2*T*‖critical k c‖
  inside : ∀ i ≤ k, ‖critical i c‖ < R → ‖critical i c‖ ≤ (1-δ)*R

public theorem field (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k : ℕ},
      InfiniteReturns c → Shielded c k B → ∃ R, Field c k T R δ := by
  have q := one_pos.trans_le t
  obtain ⟨ε,e,H⟩ := Sweep.hole b t q
  let δ := min (ε/(2*T)) (1/2)
  have d : 0 < δ := by unfold δ;positivity
  have j := (le_div_iff₀ (show 0 < 2*T by positivity)).mp
    (show δ ≤ ε/(2*T) by exact min_le_left _ _)
  refine ⟨δ,d,?_⟩
  intro c k s h
  have p := norm_pos_iff.mpr (s.no_center k)
  obtain ⟨R,⟨l,u⟩,F⟩ := H (x:=0) s h (by rw [norm_zero];positivity)
  refine ⟨R,(mul_pos q p).trans_le l,d,by
    linarith only [show δ ≤ 1/2 from min_le_right _ _],l,u,?_⟩
  intro i v w
  have z := F i v
  rw [dist_zero_right,abs_of_neg (sub_neg.mpr w)] at z
  linarith only [z,mul_le_mul_of_nonneg_right j p.le,mul_le_mul_of_nonneg_left u d.le]

@[expose] public def anchors (c : ℂ) (k : ℕ) (R δ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Iic k).filter (fun i ↦ ∃ g, Window c 0 i i R δ g)

public lemma mem_anchors :
    i ∈ anchors c k R δ ↔ i ≤ k ∧ ∃ g, Window c 0 i i R δ g := by
  classical
  rw [anchors,Finset.mem_filter,Finset.mem_Iic]

public lemma Window.anchor (a : Field c k T R δ) (h : Window c 0 n m R δ g)
    (l : m ≤ k) (u : c ∈ g '' Renorm.disk) :
    Window c 0 m m R δ g := by
  obtain ⟨v,e,y⟩ := u
  obtain ⟨B,F⟩ := coord_at h.chart e
  rw [y,← critical_eq] at B F
  refine ⟨h.chart,h.zero,?_,?_⟩
  · rw [dist_zero_right];exact a.inside m l (mem_ball_zero_iff.mp B)
  rw [F,y,Nat.sub_self]
  rfl

public lemma Window.contains (h : Window c 0 m m R δ g) (d : 0 < δ) :
    c ∈ g '' Renorm.disk := by
  refine ⟨_,coord_inside h.chart.pos _ (mem_ball.mpr
    (by linarith only [h.endpt,mul_pos d h.chart.pos])),?_⟩
  rw [h.base,Nat.sub_self]
  rfl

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
