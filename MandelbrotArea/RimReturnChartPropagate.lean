module

public import MandelbrotArea.RimReturnChartSquare
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Propagating zeros of an analytic limit through one inverse chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}

/-- The hypotheses only involve the part of the chart used for the
continuation. In particular the limiting form need not be entire. -/
public structure Span (G : ℂ → ℂ) (v : ℂ) (D O : Set ℂ) : Prop where
  source : IsOpen D
  connected : IsPreconnected D
  critical : 0 ∈ G '' D
  analytic : AnalyticOnNhd ℂ G D
  one : InjOn G D
  lift : region G D ⊆ O
  target : MapsTo (fun y ↦ v*y) D O

namespace Span
variable (a : Span G v D O)
include a

public lemma deriv_ne (m : y ∈ D) : deriv G y ≠ 0 :=
  a.one.deriv_ne_zero a.source m (a.analytic y m)

public lemma opened {V : Set ℂ} (s : V ⊆ D) (b : IsOpen V) :
    IsOpen (region G V) := by
  have r : IsOpen (G '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z,e,rfl⟩
    rw [← (a.analytic z (s e)).hasStrictDerivAt.map_nhds_eq (a.deriv_ne (s e))]
    exact Filter.image_mem_map (b.mem_nhds e)
  exact r.preimage (continuous_id'.pow 2)

public lemma through : IsPreconnected (region G D) :=
  square_connected (a.connected.image G a.analytic.continuousOn) a.critical

public theorem balance (u : IsPreconnected O) (h : AnalyticOnNhd ℂ H O)
    (n : ¬EqOn H 0 O) (o : IsOpen V₀) (j : V₀.Nonempty)
    (s : V₀ ⊆ D) (r : Direct G H v V₀) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ y ∈ D, ∀ z : ℂ, z^2 = G y →
      4*G y*v^2*H (v*y) = A*((deriv G y)^2*H z) := by
  let I (z : ℂ) := invFunOn G D (z^2)
  have m {z : ℂ} (e : z ∈ region G D) : I z ∈ D ∧ G (I z) = z^2 :=
    invFunOn_pos e
  have c : AnalyticOnNhd ℂ I (region G D) := by
    intro z e
    have l := inverse_analytic a.source a.one (m e).1 (a.analytic _ (m e).1)
    rw [(m e).2] at l
    exact l.comp (f:=fun x : ℂ ↦ x^2) (analyticAt_id.fun_pow 2)
  let P (x : ℂ) := (deriv G (I x))^2*H x
  let Q (x : ℂ) := 4*x^2*v^2*H (v*I x)
  have p : AnalyticOnNhd ℂ P (region G D) := by
    intro z e
    exact (((a.analytic.deriv _ (m e).1).comp (c z e)).pow 2).mul (h _ (a.lift e))
  have q : AnalyticOnNhd ℂ Q (region G D) := by
    intro z e
    exact ((analyticAt_const.mul (analyticAt_id.pow 2)).mul analyticAt_const).mul
      ((h _ (a.target (m e).1)).comp (f:=fun x ↦ v*I x) ((analyticAt_const (v:=v)).fun_mul (c z e)))
  have g : region G V₀ ⊆ region G D := preimage_mono (image_mono s)
  have b := a.opened s o
  have w : ∃ z ∈ region G V₀, P z ≠ 0 := by
    by_contra! l
    obtain ⟨y,t⟩ := j
    obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (G y) (by decide : 0 < (2:ℕ))
    have f : z ∈ region G V₀ := ⟨y,t,e.symm⟩
    apply n
    apply h.eqOn_zero_of_preconnected_of_eventuallyEq_zero u (a.lift (g f))
    filter_upwards [b.mem_nhds f] with x hx
    exact (mul_eq_zero.mp (l x hx)).resolve_left
      (pow_ne_zero _ (a.deriv_ne (m (g hx)).1))
  obtain ⟨A,t,f⟩ := proportional a.through b g p q w (by
    intro z e
    obtain ⟨y,k,l⟩ := e
    change G y = z^2 at l
    have i : I z = y := a.one (m (g ⟨y,k,l⟩)).1 (s k) ((m (g ⟨y,k,l⟩)).2.trans l.symm)
    unfold P Q
    rw [i,← l]
    exact r y k z l.symm)
  refine ⟨A,t,?_⟩
  intro y k z l
  have d := f z ⟨y,k,l.symm⟩
  have i : I z = y := a.one (m ⟨y,k,l.symm⟩).1 k ((m ⟨y,k,l.symm⟩).2.trans l)
  unfold P Q at d
  rwa [i,l] at d

end Span

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
