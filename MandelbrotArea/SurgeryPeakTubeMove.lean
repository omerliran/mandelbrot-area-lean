module

public import MandelbrotArea.SurgeryPeakTubePath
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
# Joint control of path, branches and peak at the same preimage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace PeakTube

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

public theorem move (b : 100000 ≤ B) (u : 2*(K+1)+1 ≤ (2*B^2)^2)
    (p : 0 < η) (r' : η ≤ 1) (a : 1 ≤ M) (t₀ : K ≤ M) (α : 16 ≤ M*η) (l : 8*L ≤ M)
    (s : c ∈ exceptional) (g : clear c R n) (h : Core c R r D H) (o : 0 < r)
    (m₀ : x ∈ marks c n R r) (y₀ : (quad c)^[n] y = 0) (e : y ≠ x)
    (d₀ : 0 < dist x c) (X : ∀ z ∈ zeros c n, dist x c ≤ K*dist z c)
    (C : ∀ t : ℝ, 0 < t →
      Growth.Crossing (PhaseTube.region c n T η (dist x c)) (t*dist x c) c x)
    (z : (M*rootCost (lengthScale B))*dist y x < dist x c)
    (x₀ : (quad c)^[n] x = 0) :
    ∃ w i j k, Stop c w n i j k (dist x c) B K H (T+1) (η/2) L := by
  have t := one_pos.trans_le a
  let d := dist x c
  change 0 < d at d₀
  change _ < d at z
  have U : d/M ≤ η/2/8*d := by
    rw [div_le_iff₀ t]
    linarith only [mul_le_mul_of_nonneg_right α d₀.le]
  have Y := C (η/8) (by positivity)
  have q := dist_pos.mp (show 0 < dist x c from d₀)
  have V : Path c x n d T η :=
    ⟨PhaseTube.inside Y.reverse q.symm,PhaseTube.inside Y q,Y⟩
  have U' : d/M ≤ η/2*d := by linarith only [U,mul_pos p d₀]
  obtain ⟨w,I,W,v,U₀,G,P⟩ := centered x₀ y₀ e
    (fun i k a l ↦ V.clear d₀ p r' i k a (ball_subset_ball U' l))
    (lengthScale_large b) (r:=d/M) ((lt_div_iff₀' t).mpr (by linarith only [z]))
  have w₀ := (mem_ball.mp I).le
  have J : ∀ z ∈ zeros c n, dist w c ≤ (K+1)*dist z c := by
    intro z Z
    have E : dist w x ≤ dist z c := by
      exact w₀.trans ((div_le_iff₀' t).mpr ((X z Z).trans
        (mul_le_mul_of_nonneg_right t₀ dist_nonneg)))
    linarith only [dist_triangle w x c,E,X z Z]
  obtain ⟨i,j,k,F,T₀⟩ := long_two s b u W J G
  have Q := P j F.step.stop T₀
  rw [show 8*(d/M)*Rescaling.speed c j w = 8*(d*Rescaling.speed c j w)/M by ring,
    one_lt_div t] at Q
  exact ⟨w,i,j,k,F,Rescaling.transport g h o m₀ (mul_pos (half_pos p) d₀)
    (by linarith only [w₀,U,mul_pos p d₀]) (V.clear d₀ p r'),d₀,X,
    V.moved d₀ r' (w₀.trans U) (C _ (by positivity)),by linarith only [Q,l]⟩

end PeakTube

end
end MandelbrotArea.Periods.Surgery
