module

public import MandelbrotArea.RimReturnGapPowerRecord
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
# Control near a weighted minimum over the last inverse step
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

namespace Record
variable (M : Record c x g k m n L R K T ρ)

public structure Near (c : ℂ) (g : ℂ → ℂ) (m n i : ℕ) (K L : ℝ) : Prop where
  site : Carried c g m i
  early : i ≤ n
  late : n < i+m
  near : dist (critical i c) (critical n c) ≤ K*‖dyn c n‖*L^2

include M

public lemma trivial : (m:ℝ) ≤ 1*n := by
  rw [one_mul]
  exact_mod_cast M.here.1

public lemma tiny : K*‖dyn c n‖ ≤ ρ := by
  have r := M.large
  linarith only [M.small M.trivial,show 0 ≤ K*‖dyn c n‖ by positivity]

public lemma tight (d : dist (critical i c) (critical n c) ≤ K*‖dyn c n‖*L^2) :
    dist (critical i c) x ≤ 2*ρ*L^2/10^9 := by
  linarith only [dist_triangle (critical i c) (critical n c) x,d,M.inner,
    mul_le_mul_of_nonneg_right (M.small M.trivial) (sq_nonneg L),
    mul_nonneg M.pos.le (sq_nonneg L)]

public lemma localized (d : dist (critical i c) (critical n c) ≤ K*‖dyn c n‖*L^2) :
    dist (critical i c) x ≤ 2*ρ*L^2 := by
  linarith only [M.tight d,mul_nonneg M.pos.le (sq_nonneg L)]

public lemma margin (d : dist (critical i c) (critical n c) ≤ K*‖dyn c n‖*L^2) :
    dist (critical i c) x + 2*ρ*L^2 ≤ R := by
  linarith only [M.localized d,M.width,mul_nonneg M.pos.le (sq_nonneg L)]

public lemma range (d : dist (critical i c) (critical n c) ≤ K*‖dyn c n‖*L^2) :
    dist (critical i c) c ≤ (T+2)*L^2 := by
  linarith only [M.localized d,M.close,dist_triangle (critical i c) x c,
    mul_le_mul_of_nonneg_right M.cap (sq_nonneg L),sq_nonneg L]

public lemma initial : Near c g m n n K L := by
  have h := M.large
  refine ⟨M.here,le_rfl,by simpa using M.depth,?_⟩
  rw [dist_self]
  positivity

public lemma distortion (w : Near c g m n i K L) (p : 0 < β) (u : β ≤ 1) (q : (m:ℝ) ≤ β*n) :
    ‖dyn c i‖ ≤ ‖dyn c n‖*(1+β/1000) := by
  have l := M.pos
  have b := M.scale
  rcases w.early.eq_or_lt with rfl|h
  · linarith only [mul_nonneg p.le (norm_nonneg (dyn c i))]
  have r := M.here.recenter M.chart (by positivity) (M.margin M.initial.near) w.early
    (show n-i ≤ m by have := w.late;omega)
  have d : dist (critical i c) (critical n c) ≤ (β/10000)^2*(2*ρ*L^2) := by
    linarith only [w.near,mul_le_mul_of_nonneg_right (M.small q) (sq_nonneg L),
      mul_le_mul_of_nonneg_right u (show 0 ≤ β^2*ρ*L^2 by positivity),
      show 0 ≤ β^2*ρ*L^2 by positivity]
  have Y : (1+β/10000)^3 ≤ 1+β/1000 := by
    linarith only [p,mul_le_mul_of_nonneg_right u p.le,mul_le_mul_of_nonneg_right u (sq_nonneg β)]
  rw [mul_comm ‖dyn c n‖]
  exact (inverse_ratio (no_short M.returns _) r h (by positivity) (by linarith only [u]) d).trans
    (mul_le_mul_of_nonneg_right Y (norm_nonneg _))

public lemma upper (w : Near c g m n i K L) : ‖dyn c i‖ ≤ 8*‖dyn c n‖ := by
  linarith only [M.distortion w one_pos le_rfl M.trivial,norm_nonneg (dyn c n)]

public lemma lower (w : Near c g m n i K L) : ‖dyn c n‖ ≤ 2*‖dyn c i‖ := by
  have r := M.ratio M.trivial w.early w.site
    (show (i:ℝ) ≤ 1*n by rw [one_mul];exact_mod_cast w.early)
    (δ:=1) (by simpa only [one_pow,one_mul] using w.near)
  linarith only [r,norm_nonneg (dyn c n)]

public lemma common {I : Finset ℕ} (h : I.Nonempty) (a : ∀ i ∈ I, Near c g m n i K L) :
    ∃ j : ℕ, 0 < j ∧ ∀ i ∈ I, i ≤ k+1 ∧ dist (critical i c) c ≤ (T+2)*L^2 ∧
      Forward c j i (2*ρ*L^2) := by
  obtain ⟨j,u,v⟩ := Finset.exists_min_image I id h
  have l := M.pos
  have b := M.scale
  have z := (a j u).late
  refine ⟨j,M.depth.trans_le (a j u).site.1,?_⟩
  intro i w
  have e := a i w
  have o := e.early
  refine ⟨o.trans M.top,M.range e.near,forward M.returns (v i w)
    (e.site.recenter M.chart (by positivity) (M.margin e.near) (v i w) (by omega)) ?_ ?_⟩
  · linarith only [M.upper e,M.lower (a j u)]
  linarith only [M.upper (a j u),M.lower e]

end Record

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
