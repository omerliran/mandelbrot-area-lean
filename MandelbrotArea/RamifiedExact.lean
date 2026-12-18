module

public import MandelbrotArea.RamifiedSmall
public import MandelbrotArea.DoubleSpacing
public import MandelbrotArea.CubicVacancy
public import MandelbrotArea.GeometricPeriod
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
# An exact center on the boundary of the maximal parameter disk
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

public lemma finite (n : ℕ) : {H : ↑components | period H ≤ n}.Finite := by
  apply ((Set.finite_Iic n).biUnion (fun i _ ↦ Collar.finite i)).subset
  exact fun H v ↦ mem_iUnion₂.mpr ⟨period H,v,rfl⟩

public structure Stops (c z : ℂ) (n : ℕ) (H : ↑components) : Prop where
  dist_eq : dist c (central H).val = reach c z n
  data : ∃ (R : ℝ) (j q : ℕ) (f : ℂ → ℂ), reach c z n < R ∧
    0 < j ∧ j+q=n ∧ period H = q+1 ∧ Pull c R q f ∧ f c = (quad c)^[j] z ∧
    f (central H) = (central H).val

public lemma Stops.le (h : Stops c z n H) : period H ≤ n := by
  obtain ⟨_,_,_,_,_,u,v,w,_⟩ := h.data
  omega

public theorem stops (s : InfiniteReturns c) (p : 0 < n) (e : (quad c)^[n] z = 0) :
    ∃ H, Stops c z n H := by
  let r := reach c z n
  have b : 0 < r := positive s p e
  have f : ∀ᶠ R in 𝓝[>] r, ∀ H ∈ {H : ↑components | period H ≤ n},
      r < dist c (central H).val → R < dist c (central H).val := by
    refine (eventually_all_finite (finite n)).mpr fun H _ ↦ ?_
    by_cases l : r < dist c (central H).val
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds l)]
        with _ d _ using d
    exact Eventually.of_forall fun _ a ↦ (l a).elim
  obtain ⟨R,h,l⟩ := (f.and self_mem_nhdsWithin).exists
  have y : r < R := l
  have t : Route.Collision c z n R :=
    not_not.mp (mt (Route.continues_iff (b.trans y) e).mpr (fails p y))
  obtain ⟨j,q,g,a,d,i,u,v,x,k⟩ := t
  obtain ⟨H,w,o⟩ := Sublevel.exact_center (Marked.first_hit u x k)
  refine ⟨H,?_,R,j,q,g,y,d,i,o,u,v,by rwa [w]⟩
  have m : dist c a < R := by rwa [mem_ball,dist_comm] at x
  rw [w]
  apply le_antisymm
  · by_contra! m'
    have t := h H (show period H ≤ n by omega) (by rwa [w])
    rw [w] at t
    exact m.not_ge t.le
  by_contra! t
  obtain ⟨S,l',k'⟩ := exists_between t
  have w : S ≤ R := (k'.trans y).le
  obtain ⟨g',u',v'⟩ := regular_of_lt s p e k'
  have t' : Route.Collision c z n S :=
    ⟨j,q,g,a,d,i,Route.restrict u (ball_subset_ball w),v,
      mem_ball.mpr (by rwa [dist_comm]),k⟩
  exact t'.blocks (dist_nonneg.trans_lt l') u' v'

public lemma beyond (s : c ∉ attracting) (H : ↑components) :
    infDist c Mᶜ < dist c (central H).val := by
  obtain ⟨y,v,w⟩ := LocalSize.exterior_near s H
  rw [dist_comm y] at w
  exact lt_of_le_of_lt (infDist_le_dist_of_mem v) w

end
end MandelbrotArea.Periods.Ramified
