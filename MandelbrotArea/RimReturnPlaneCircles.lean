module

public import MandelbrotArea.RimReturnPlanePatch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Circles of target values separated from boundary pairs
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
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
/-- A holomorphic disk embedded near a closed disk cannot enclose a hole. -/
@[expose] public def Fills (U : Set ℂ) :=
  ∀ {D : Set ℂ} {ψ : ℂ → ℂ} {y : ℂ} {r : ℝ}, 0 < r → IsOpen D →
    AnalyticOnNhd ℂ ψ D → InjOn ψ D → closedBall y r ⊆ D →
    MapsTo ψ (sphere y r) U → ψ y ∈ U

/-- At arbitrarily small radii the whole target circle misses the finite
boundary values, simultaneously at every source boundary point. -/
@[expose] public def Clear (U : Set ℂ) (f : ℂ → ℂ) :=
  ∀ (y : ℂ) (ε : ℝ), 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
    ∀ x ∈ closure U, x ∉ U → ∀ z ∈ sphere y r, ¬ Pair U f x z

public lemma Fills.missing (u : Fills U) (m : x ∉ U) (p : 0 < r) :
    ∃ z ∈ sphere x r, z ∉ U := by
  by_contra! h
  exact m (u (ψ:=id) p isOpen_univ analyticOnNhd_id (injOn_id _) (subset_univ _) h)

public lemma touch (o : IsOpen W) (j : IsPreconnected D) (q : (D ∩ W).Nonempty)
    (m : x ∈ D) (b : x ∉ W) : ∃ z ∈ D, z ∈ closure W ∧ z ∉ W := by
  by_contra! h
  exact b (j.subset_of_closure_inter_subset o q (fun y a ↦ h _ a.2 a.1) m)

public lemma rejoin {V : Set ℂ} (j : w ∈ V) (b : x ∈ closure (connectedComponentIn V w))
    (m : x ∈ V) : x ∈ connectedComponentIn V w := by
  let W := connectedComponentIn V w
  have J : IsPreconnected W := isPreconnected_connectedComponentIn
  have P : IsPreconnected (insert x W) :=
    J.subset_closure (subset_insert x W) (insert_subset b subset_closure)
  exact P.subset_connectedComponentIn (mem_insert_of_mem x (mem_connectedComponentIn j))
    (insert_subset m (connectedComponentIn_subset V w)) (mem_insert x W)

public lemma radius_hit (c : IsPreconnected S) (l : y ∈ closure S) (j : w ∈ S)
    (t : 0 < r) (d : r < dist w y) : ∃ z ∈ S, z ∈ sphere y r := by
  obtain ⟨b,v,k⟩ := Metric.mem_closure_iff.mp l r t
  obtain ⟨z,q,e⟩ := c.intermediate_value v j
    (continuous_id.dist (continuous_const (y:=y))).continuousOn
      (show r ∈ Icc (dist b y) (dist w y) from ⟨by rw [dist_comm]; exact k.le,d.le⟩)
  exact ⟨z,q,mem_sphere.mpr e⟩

public theorem Clear.rim (q : Clear U f) (u : Fills U) (o : IsOpen D)
    (h : AnalyticOnNhd ℂ g D) (i : InjOn g D) (O : IsOpen W) (J : IsPreconnected W)
    (k : W ⊆ D) (s : W ⊆ U) (e : EqOn f g W)
    (a : ∀ x ∈ D, x ∈ closure W → x ∈ U → x ∈ W)
    (m : w ∈ W) (l : x ∈ D) (v : x ∈ closure W) : x ∈ W := by
  by_contra n
  have A := open_image o h i
  obtain ⟨b,B,t⟩ := Metric.isOpen_iff.mp A _ (mem_image_of_mem g l)
  have d : 0 < dist (g w) (g x) :=
    dist_pos.mpr (fun r ↦ n ((i (k m) l r) ▸ m))
  obtain ⟨r,p,r₀,F₀⟩ := q (g x) _ (lt_min B d)
  have V : closedBall (g x) r ⊆ g '' D :=
    (closedBall_subset_ball (lt_min_iff.mp r₀).1).trans t
  have T : sphere (g x) r ⊆ g '' D := sphere_subset_closedBall.trans V
  let ψ := invFunOn g D
  obtain ⟨G,I⟩ := lift_image o h i
  have X : IsPreconnected (ψ '' sphere (g x) r) :=
    (isPreconnected_sphere (by simp) _ _).image ψ (G.continuousOn.mono T)
  obtain ⟨_,⟨z,Y,rfl⟩,L⟩ := radius_hit (J.image g (h.continuousOn.mono k))
    (mem_closure_image (h x l).continuousAt v) (mem_image_of_mem g m) p (lt_min_iff.mp r₀).2
  have E : (ψ '' sphere (g x) r ∩ W).Nonempty :=
    ⟨z,⟨g z,L,i.leftInvOn_invFunOn (k Y)⟩,Y⟩
  have H₁ : closure W ∩ (ψ '' sphere (g x) r) ⊆ W := by
    rintro _ ⟨c,⟨z,t,rfl⟩⟩
    have Z : ψ z ∈ D := (invFunOn_pos (T t)).1
    apply a _ Z c
    by_contra N
    have P := Pair.of_eq s e c (h _ Z).continuousAt
    rw [show g (ψ z) = z from (invFunOn_pos (T t)).2] at P
    exact F₀ _ (closure_mono s c) N _ t P
  have J₁ := X.subset_of_closure_inter_subset O E H₁
  have L₁ := u p A G I V (fun z y ↦ s (J₁ (mem_image_of_mem ψ y)))
  rw [i.leftInvOn_invFunOn l] at L₁
  exact n (a _ l v L₁)

public theorem Flow.pair_zero (p : Flow U f H a) (q : Clear U f) (u : Fills U)
    (n : x ∉ U) (h : H x ≠ 0) (j : Pair U f x y) : H y = 0 := by
  by_contra b
  obtain ⟨R,w,g,r,m,l,o,i,e⟩ := p.patch h b j
  let W := connectedComponentIn (U ∩ ball x R) w
  have w₀ : w ∈ U ∩ ball x R := ⟨m,l⟩
  have Z : w ∈ W := mem_connectedComponentIn w₀
  have O : IsOpen W := (p.op.inter isOpen_ball).connectedComponentIn
  have J : IsPreconnected W := isPreconnected_connectedComponentIn
  have d : W ⊆ U ∩ ball x R := connectedComponentIn_subset _ _
  have s := d.trans inter_subset_left
  have k := d.trans inter_subset_right
  have E := (p.hol.mono s).eqOn_of_preconnected_of_eventuallyEq (o.mono k) J Z e
  obtain ⟨z,t,v,y⟩ := touch O (convex_ball _ _).isPreconnected ⟨w,l,Z⟩
    (mem_ball_self r) (fun a ↦ n (s a))
  exact y (q.rim u isOpen_ball o i O J k s E
    (fun _ L P Q ↦ rejoin w₀ P ⟨Q,L⟩) Z t v)

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
