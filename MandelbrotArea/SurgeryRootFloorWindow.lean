module

public import MandelbrotArea.SurgeryLastDiskCoverage
public import MandelbrotArea.RescalePeak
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
# A collision supplies a large physical derivative on the prescribed window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RootFloor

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
open LastDisk

public theorem collision_window (o : 0 < r) (b : 1 ≤ B) (p : 0 < R) (k : R ≤ B)
    (e : 0 < ε) (l : 3*R ≤ B*ε)
    (d : ∀ j < n, ∀ z ∈ ball a r, (quad c)^[j] z ≠ 0)
    (t : ¬ InjOn ((quad c)^[n]) (ball a (r/(16*B)))) :
    ∃ w ∈ ball a (r/2), ∃ v L, Window c n w v L R ε ∧
      ∃ j < n, Rescaling.slope L j = 1 ∧ 4*B ≤ r/2*Rescaling.speed c j w := by
  obtain ⟨w,m,J,u,j,s,⟨i,z,q⟩,g⟩ := from_collision o b d t
  let v := ((J:ℂ)⁻¹)
  have nrm : ‖v‖ = J⁻¹ := by
    unfold v
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  have y {x} (h : x ∈ ball (0:ℂ) B) : w+v*x ∈ ball w ((r/2-dist w a)/2) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,nrm,inv_mul_lt_iff₀ u]
    linarith only [j,mem_ball_zero_iff.mp h,b]
  have W : ∃ L, Window c n w v L R ε := by
    apply open_window (c:=c) (n:=n) (w:=w) p k e l
      (norm_pos_iff.mp (by rw [nrm]; positivity))
    · intro h i x g
      apply d h i
      rw [mem_ball]
      linarith only [o,mem_ball.mp m,dist_triangle (w+v*x) w a,mem_ball.mp (y g)]
    · intro k u' x h
      rw [nrm,inv_mul_le_iff₀ u,mul_comm J]
      exact g k u' _ (y h)
    · intro k h
      rw [nrm,inv_mul_le_iff₀ u,mul_one]
      exact s k h
    exact ⟨i,z,by rw [nrm,q,inv_mul_cancel₀ u.ne']⟩
  obtain ⟨L,H⟩ := W
  refine ⟨w,m,v,L,H,i,z,?_,?_⟩
  · rw [PeakTube.speed_eq H z,nrm,q,inv_mul_cancel₀ u.ne']
  rw [q]
  linarith only [j,mul_nonneg (dist_nonneg (x:=w) (y:=a)) u.le]

end RootFloor

end
end MandelbrotArea.Periods.Surgery
