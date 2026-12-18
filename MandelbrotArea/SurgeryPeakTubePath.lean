module

public import MandelbrotArea.SurgeryPeakTubeTwo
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
# Moving the marked corridor to a root with large logarithmic derivative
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

public structure Path (c x : ℂ) (n : ℕ) (d T η : ℝ) : Prop where
  left : c ∈ PhaseTube.region c n T η d
  right : x ∈ PhaseTube.region c n T η d
  cross : Growth.Crossing (PhaseTube.region c n T η d) (η/8*d) c x

public lemma Path.moved (h : Path c x n d T η) (p : 0 < d) (r : η ≤ 1)
    (l : dist w x ≤ η/2/8*d)
    (g : Growth.Crossing (PhaseTube.region c n T η d) (η/2/8*d) c x) :
    Path c w n d (T+1) (η/2) := by
  have a : 0 ≤ η := by
    have := dist_nonneg.trans l
    by_contra! t
    exact (mul_neg_of_neg_of_pos (by linarith only [t]) p).not_ge this
  have Z : PhaseTube.region c n T η d ⊆ PhaseTube.region c n (T+1) (η/2) d :=
    fun z m ↦ PhaseTube.enlarge r p m (by rw [dist_self];positivity)
  have E := PhaseTube.enlarge r p h.right (by linarith only [l,mul_nonneg a p.le] :
    dist w x ≤ η/2*d)
  refine ⟨Z h.left,E,?_⟩
  exact fun _ b u ↦ u x (Z h.right) w E ((dist_comm _ _).trans_le l)
    (g.mono Z _ b u)

public lemma Path.clear (h : Path c x n d T η) (p : 0 < d) (q : 0 < η) (r : η ≤ 1)
    (i : ℕ) (l : i < n) (z) (b : z ∈ ball x (η/2*d)) : (quad c)^[i] z ≠ 0 :=
  PhaseTube.free p (half_pos q) (PhaseTube.enlarge r p h.right (mem_ball.mp b).le) l

public structure Stop (c w : ℂ) (n i j k : ℕ) (d B K H T η L : ℝ) : Prop where
  pair : Rescaling.Two c w n B i j k
  carry : Transported c w n H
  pos : 0 < d
  safe : ∀ z ∈ zeros c n, d ≤ K*dist z c
  path : Path c w n d T η
  fast : L < d*Rescaling.speed c j w

end PeakTube

end
end MandelbrotArea.Periods.Surgery
