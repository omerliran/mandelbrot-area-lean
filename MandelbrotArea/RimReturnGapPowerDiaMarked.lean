module

public import MandelbrotArea.RimReturnGapPowerDiaEffect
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
# Early contacts and signed derivative comparisons on arbitrary disks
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

open Surgery.LocalProduct
variable {V₀ : ℝ}

@[expose] public def Along (c : ℂ) (n i j m : ℕ) (A ε V₀ : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ m → Control c n i j k (critical (n-k) c) A ε V₀

@[expose] public def Across (c x : ℂ) (n i j m : ℕ) (R δ A ε V₀ : ℝ) (g : ℂ → ℂ) : Prop :=
  (Window c x n m R δ g ∧ Along c n i j m A ε V₀) ∨
  ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
    Window c x i k R δ (cut c g m k) ∧
    Window c x n k R δ (-(cut c g m k)) ∧
    Along c n i j (k-1) A ε V₀ ∧ Control c n i j k (-critical (n-k) c) A ε V₀

@[expose] public def Disks (c : ℂ) (n i j q : ℕ) (δ A ε V₀ : ℝ) : Prop :=
  ∀ {x : ℂ} {R : ℝ}, 0 < R → ‖x‖ ≤ (1-2*δ)*R →
    dist (critical n c) x ≤ (1-2*δ)*R →
    ∃ m < i, q*(m+1) < i+1 ∧ critical m c ∈ ball x R ∧
      ∃ g, Window c x i m R δ g ∧ c ∈ g '' Renorm.disk ∧ Across c x n i j m R δ A ε V₀ g

public lemma across (s : InfiniteReturns c) (d : 0 < δ) (p : 0 < C) (a : 0 < A)
    (r : ‖critical n c‖ ≤ 2*R) (f : Fork c x n i m R δ C g) (h : Witness c n i j K V₀)
    (b : A*C*Span.scaleCost ≤ K)
    (e : 8*C*dist (critical i c) (critical n c) ≤ ε*δ*‖critical n c‖) (t : 0 < ε) :
    Across c x n i j m R δ A ε (C*V₀) g := by
  have Y {l : ℕ} (T : Track c n i l R δ C) : Along c n i j l A ε (C*V₀) := by
    intro k w o
    exact effect s d p a r (T k w o) h b e t
  rcases f with ⟨W,U⟩|⟨k,w,l,B,G,U,V⟩
  · exact Or.inl ⟨W,Y U⟩
  exact Or.inr ⟨k,w,l,B,G,Y U,effect s d p a r V h b e t⟩

public lemma fraction (u : (q:ℝ)^3*‖dyn c (i+1)‖ ≤ θ)
    (a : θ*((m:ℝ)+1)^3 < ((i:ℝ)+1)^3*‖dyn c (i+1)‖) :
    q*(m+1) < i+1 := by
  by_contra! v
  have z : (i:ℝ)+1 ≤ q*((m:ℝ)+1) := by exact_mod_cast v
  have H := pow_le_pow_left₀ (show (0:ℝ) ≤ i+1 by positivity) z 3
  rw [mul_pow] at H
  linarith only [a,mul_le_mul_of_nonneg_right H (norm_nonneg (dyn c (i+1))),
    mul_le_mul_of_nonneg_right u (show 0 ≤ ((m:ℝ)+1)^3 by positivity)]

public theorem disks (d : 0 < δ) (a : 0 < A) (e : 0 < ε) (q : ℕ) :
    ∃ C η θ : ℝ, 0 < C ∧ 0 < η ∧ 0 < θ ∧ ∀ {c : ℂ} {n i j : ℕ} {K V₀ : ℝ},
      InfiniteReturns c → Witness c n i j K V₀ → A*C*Span.scaleCost ≤ K →
      dist (critical i c) (critical n c) ≤ η*‖critical n c‖ →
      ‖dyn c (i+1)‖ ≤ θ → Disks c n i j q δ A ε (C*V₀) := by
  obtain ⟨C,p,W⟩ := fork d
  obtain ⟨B,b,F⟩ := encounter d
  let η := min (δ/2) (ε*δ/(8*C))
  let θ := B/((q:ℝ)^3+1)
  have J : 0 < η := by unfold η;positivity
  have Y : 0 < θ := by unfold θ;positivity
  refine ⟨C,η,θ,p,J,Y,?_⟩
  intro c n i j K V₀ s h u v w x R l z y
  have r : ‖critical n c‖ ≤ 2*R := by
    have T := dist_triangle (critical n c) x 0
    rw [dist_zero_right,dist_zero_right] at T
    linarith only [T,z,y,mul_pos d l]
  have t : dist (critical i c) x ≤ (1-δ)*R := by
    have H := (mul_le_mul_of_nonneg_right (show η ≤ δ/2 from min_le_left _ _)
      (norm_nonneg (critical n c))).trans (mul_le_mul_of_nonneg_left r (half_pos d).le)
    linarith only [H,v,y,dist_triangle (critical i c) (critical n c) x]
  have U : ‖dyn c (i+1)‖*((q:ℝ)^3+1) ≤ B := (le_div_iff₀ (by positivity)).mp w
  obtain ⟨m,H,M,P,g,G,D⟩ := F s l (by linarith only [z,mul_pos d l]) t
    (by linarith only [U,show 0 ≤ ‖dyn c (i+1)‖*(q:ℝ)^3 by positivity])
  refine ⟨m,H,fraction (θ:=B) (by linarith only [U,norm_nonneg (dyn c (i+1))]) M,P,g,G,D,?_⟩
  have L := h.1
  apply across s d p a r (W G H.le (by omega) (by linarith only [y,mul_pos d l])) h u _ e
  have X := (le_div_iff₀ (show 0 < 8*C by positivity)).mp
    (show η ≤ ε*δ/(8*C) from min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_right X (norm_nonneg (critical n c)),
    mul_le_mul_of_nonneg_left v p.le]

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
