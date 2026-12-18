module

public import MandelbrotArea.PostcriticalPartition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Interior orbits cannot accumulate in the interior

A bound on the dynamical derivatives forces every limit point of an
orbit to lie in every tower. An interior limit would then force two
distinct visits to the same small ball to have the same time modulo
arbitrarily large return periods.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Julia
variable {F : ℕ → ℕ}

public lemma in_towers (s : Level c q U V) (t : Tendsto F atTop atTop)
    (b : ∀ i, ‖mulAt c x i‖ ≤ R)
    (l : Tendsto (fun i ↦ point c x (F i)) atTop (𝓝 y)) : y ∈ tower c q U := by
  by_contra e
  have p : 0 < R := (by simp [mulAt,orbit] : 0 < ‖mulAt c x 0‖).trans_le (b _)
  obtain ⟨r,h,u⟩ := (zone s).uniform (param s) e p
  obtain ⟨i,j,v⟩ := ((t.eventually u).and (Metric.tendsto_nhds.mp l r h)).exists
  exact (j x v).not_ge (b _)

public lemma distinct_interior (s : InfiniteReturns c) (r : Level c q U V)
    (m : x ∈ interior (body c)) (a : i < q) (b : j < q)
    (h : x ∈ tile c q U i) (d : x ∈ tile c q U j) : i = j := by
  by_contra v
  have e : point c x q = x := point_contact r a b v h d
  exact Separation.boundary e (all_repelling s r.pos e) m

public lemma separated_hits (s : InfiniteReturns c) (r : Level c q U V)
    (m : IsPreconnected S) (v : S ⊆ interior (body c)) (p : (S ∩ tower c q U).Nonempty)
    (a : x ∈ S) (u : point c x i ∈ S) (b : 0 < i) (l : i < q) : False := by
  obtain ⟨y,yS,j,t,o⟩ := p
  have h := (tile_family r t.le).interior_piece m v ⟨y,yS,o⟩
  have d := distinct_interior s r (v u) t (Nat.mod_lt (i+j) r.pos) (h u) (pushed (h a) i)
  have k : q ∣ i := by
    by_cases e : i+j < q
    · rw [Nat.mod_eq_of_lt e] at d
      omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : i+j-q < q)] at d
    omega
  exact l.not_ge (Nat.le_of_dvd b k)

public theorem limit_boundary (s : InfiniteReturns c) (t : Tendsto F atTop atTop)
    (b : ∀ i, ‖mulAt c x i‖ ≤ R)
    (l : Tendsto (fun i ↦ point c x (F i)) atTop (𝓝 y)) : y ∈ frontier (body c) := by
  obtain ⟨q,U,V,r⟩ := (infinite_iff.mp s).exists
  refine ⟨subset_closure ((family_tower r).sub (in_towers r t b l)),fun a ↦ ?_⟩
  obtain ⟨δ,v,u⟩ := Metric.isOpen_iff.mp isOpen_interior _ a
  have e := l.eventually (ball_mem_nhds y v)
  obtain ⟨i,h⟩ := e.exists
  obtain ⟨j,k,m⟩ := (e.and (t.eventually (eventually_gt_atTop (F i)))).exists
  obtain ⟨n,w,U,V,d⟩ := frequently_atTop.mp (infinite_iff.mp s) (F j+1)
  exact separated_hits s d (convex_ball _ _).isPreconnected u
    ⟨_,mem_ball_self v,in_towers d t b l⟩ h (i:=F j-F i)
    (by rw [point,point,← iterate_add_apply,Nat.sub_add_cancel m.le]; exact k)
    (by omega) (by omega)

public theorem bridge (s : InfiniteReturns c) (k : IsPreconnected S)
    (a : c ∈ S) (t : critical (i+1) c ∈ S) : (S ∩ frontier (body c)).Nonempty := by
  obtain ⟨q,l,U,V,d⟩ := frequently_atTop.mp (infinite_iff.mp s) (i+3)
  have x : c ∈ tile c q U 1 := ⟨0,d.critical,by simp [quad]⟩
  refine (tile_family d (by omega : 1 ≤ q)).frontier k ⟨_,a,x⟩ (fun u ↦ ?_)
  have m := u t
  rw [← zero_start] at m
  have f : (quad c)^[i+1+1] 0 ∈ tile c q U (i+1+1) := ⟨0,d.critical,rfl⟩
  exact (infinite_iff.mp s).no_repeat _ d.pos (point_contact d (by omega : 1 < q)
    (by omega : i+1+1 < q) (by omega) m f)

end
end MandelbrotArea.Periods.Renorm.Envelope
