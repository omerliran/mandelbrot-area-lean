module

public import MandelbrotArea.SurgeryInitialTubeInject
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
# Separation of marked roots from an initial orbit test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InitialTube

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

public lemma start (s : c ∉ attracting) (b : 1 ≤ K) (p : 0 < d)
    (h : ∀ z ∈ zeros c n, d ≤ K*dist z c) (l : ‖dyn c (n+1)‖ ≤ A)
    (a : Initial c n m B) : Start c n m d K (K*scaleCost*A^2) B := by
  obtain ⟨x,e,o⟩ := Span.first_root s n
  have v := one_le_mul_of_one_le_of_one_le b Span.scale_one
  have g := mul_le_mul_of_nonneg_left o (zero_le_one.trans b)
  have t := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [Rescaling.critical_step] at t
  refine ⟨p,h,?_,a⟩
  linarith only [mul_le_mul_of_nonneg_left ((h x e).trans g) (sq_nonneg ‖dyn c n‖),
    mul_le_mul_of_nonneg_left t (zero_le_one.trans v),
    mul_nonneg (zero_le_one.trans v) (sq_nonneg A)]

public theorem isolated (H : ℝ) (N : ℕ) (t : 1 ≤ K) (A : ℝ) (b : 1 ≤ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {n m : ℕ} {R r D : ℝ},
      c ∉ attracting → n ≤ N*m → Initial c n m B → ‖dyn c (n+1)‖ ≤ A →
      0 < r → Core c R r D H → clear c R n →
      ¬ Rescaling.MarkedPair c n K M R r := by
  obtain ⟨T,η,u,q,r,P⟩ := contact_path H
  obtain ⟨M,v,F⟩ := injective N t (K*scaleCost*A^2) b (show 1 ≤ T by linarith only [u]) q r
  have a := one_pos.trans_le v
  refine ⟨M,a,?_⟩
  rintro c n m R r D s w' h t' p g S ⟨d,_,x,y,m',o,e,w,z,l,_,G,j,N'⟩
  have X := w x ⟨n,le_rfl,z⟩
  have L := o.trans_le X
  have E := dist_pos.mp L
  have Z := start s t L (fun _ i ↦ l.trans (mul_le_mul_of_nonneg_left (w _ i)
    (zero_le_one.trans t))) t' h
  have I := F Z s w' E (P p g S m' E (η/2/8) (by positivity))
  apply j (I _ (mem_ball_self (div_pos L a)) (G.trans z.symm))
  rw [mem_ball,lt_div_iff₀' a]
  apply lt_of_le_of_lt _ (N'.trans_le X)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a.le e) dist_nonneg

end InitialTube

end
end MandelbrotArea.Periods.Surgery
