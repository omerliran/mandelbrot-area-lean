module

public import MandelbrotArea.SurgeryLastDiskChain
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Strict descent on the number of iterates in a crowded last disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace LastDisk

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}
open Gap Gap.RigidReturn.Extension Gap.Rotor
variable {μ ν ρ ξ ω : ℝ}
open Gap.PhaseTube Rescaling.Span RootRing
open MandelbrotArea.Univalent MandelbrotArea.Univalent.Punctured
open InitialTube
variable {U₀ : ℕ → ℂ → ℂ} {L₀ : ℝ}

public theorem Failure.reduce (h : Failure c x n r A) (s : c ∉ attracting)
    (a : 4096 ≤ A) (e : (quad c)^[n] w = 0)
    (q : dist w c ≤ 33*r^2)
    (W : Window c n w v U₀ (Rescaling.width size) (1/192))
    (g : j+1+k = n) (z : Rescaling.slope U₀ j = 1)
    (u : 1 < ‖deriv ((quad c)^[j]) x‖^2*r^2) :
    Failure c ((quad c)^[j+1] x) k ‖(quad c)^[j] x‖ A := by
  have P := next_clear h.toClear h.close q W radius
    (room charge_one (le_max_right _ _)) g z
  obtain ⟨Z,Y⟩ := h.products s a g u
  obtain ⟨L,V⟩ := tail s e W g z
  obtain ⟨F,Q⟩ := terminal_zero e g
  rw [← Q] at L V
  have b := (offset c x j).le
  have E := inside a b Z Y F L V P.pos
  refine ⟨P,⟨_,F,E⟩,?_,b,Z,Y⟩
  linarith only [L,mul_le_mul_of_nonneg_right E (sq_nonneg ‖dyn c k‖)]

public theorem shorten :
    ∃ η : ℝ, 0 < η ∧ ∀ {c x y z : ℂ} {n : ℕ} {r A : ℝ},
      c ∉ attracting → Failure c x n r A → 4096 ≤ A →
      (quad c)^[n] y = 0 → (quad c)^[n] z = 0 →
      dist y c ≤ 32*r^2 → z ≠ y → dist z y < η*r^2 →
      ∃ k < n, ∃ x' r', Failure c x' k r' A := by
  obtain ⟨C,b,G⟩ := large
  have v := one_pos.trans_le b
  have o := one_pos.trans_le (rootCost_one size_large)
  let η := (1/(8*C))/rootCost size
  refine ⟨η,by unfold η;positivity,?_⟩
  intro c x y z n r A s h a F Q E e f
  have q := sq_pos_of_pos h.pos
  have I : rootCost size*dist z y < r^2/(8*C) := by
    rw [← lt_div_iff₀' o]
    apply f.trans_le
    unfold η
    exact le_of_eq (by ring)
  have U : r^2/(8*C) ≤ r^2 := div_le_self q.le (by linarith only [b])
  have V (i) (l : i < n) (w) (m : w ∈ ball y (r^2/(8*C))) : (quad c)^[i] w ≠ 0 :=
    h.toClear.strict l (by linarith only [dist_triangle w y c,mem_ball.mp m,U,E,q])
  obtain ⟨w,l,W,v',L,T,P⟩ := PeakTube.centered F Q e V size_large I
  obtain ⟨j,t,g⟩ := T.peak
  have X : dist w c ≤ 33*r^2 := by
    linarith only [dist_triangle w y c,mem_ball.mp l,U,E]
  have Y : C < r^2*Rescaling.speed c j w := by
    have H := P j t g
    rw [show 8*(r^2/(8*C))*Rescaling.speed c j w = (r^2*Rescaling.speed c j w)/C by
      field_simp,one_lt_div v] at H
    exact H
  obtain ⟨k,d⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n from t)
  exact ⟨k,by omega,_,_,h.reduce s a W X T d.symm g (G s h.toClear t h.close X Y)⟩

end LastDisk

end
end MandelbrotArea.Periods.Surgery
