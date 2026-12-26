module

public import MandelbrotArea.SatelliteOrderBasic
import all MandelbrotArea.SimpleCocycle
import Ray.Analytic.Analytic
import Mathlib.Topology.Order.LeftRight
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Divisibility of ray return times at every point of the central tile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open Julia Envelope Fan
variable {a c x w : ℂ} {d h p q i j r n : ℕ} {W : ℕ → ℂ} {U V K S : Set ℂ}
    {F χ g : ℂ → ℂ} {T : ℝ} {Q : ℕ → ℕ} {Y Z : ℕ → Set ℂ}

/-- An external ray returning to its angle under an iterate fixing
a point of the central filled set has return time divisible by the
level period, including for a crossed level. -/
public theorem level_ray_dvd (s : Level c q U V) (t : InfiniteReturns c)
    (m : a ∈ filled ((quad c)^[q]) U) (p : 0 < n)
    (fix : (quad c)^[n] a = a) (one : ‖w‖ = 1)
    (lim : Tendsto (Julia.path c w) (𝓝[>] 0) (𝓝 a))
    (ang : w^(2^n:ℕ) = w) : q ∣ n := by
  by_contra bad
  obtain ⟨r,eq⟩ := Nat.dvd_lcm_left n q
  have mul : q ∣ n*r := eq ▸ Nat.dvd_lcm_right n q
  have hr : 1 < r := by
    have pos := Nat.lcm_pos p s.pos
    rw [eq] at pos
    have r₀ := Nat.pos_of_mul_pos_left pos
    by_contra! k
    rw [show r = 1 by omega,mul_one] at mul
    exact bad mul
  have a₀ : a ∈ tile c q U 0 := by rwa [tile_zero]
  have y := tile_family s (Nat.zero_le q)
  refine fixed_ray_no_cycle t p fix one lim ang y.finite (tile_conn s 0).2
    y.sub a₀ ?_ hr ?_ ?_
  · refine ⟨0,by rw [tile_zero]; exact s.critical,?_⟩
    rintro rfl
    exact no_periodic t (show (0:ℂ) ∈ orbitSet c from subset_closure ⟨0,rfl⟩) p fix
  · intro z z₀
    have j := pushed z₀ (n*r)
    rwa [Nat.add_zero,Nat.mod_eq_zero_of_dvd mul,iterate_mul] at j
  intro i di z z₀ mem
  have nz : (n*i)%q ≠ 0 := by
    intro e
    have l := Nat.lcm_dvd (dvd_mul_right n i) (Nat.dvd_of_mod_eq_zero e)
    rw [eq] at l
    exact di (Nat.dvd_of_mul_dvd_mul_left p l)
  have u := pushed z₀ (n*i)
  have v := pushed a₀ (n*i)
  rw [Nat.add_zero,iterate_mul] at u v
  rw [iterate_fixed fix i] at v
  exact thin_pair s (Nat.mod_lt _ s.pos) s.pos nz ⟨u,mem⟩ ⟨v,a₀⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
