module

public import MandelbrotArea.StationaryPrincipal
public import MandelbrotArea.StationaryProfile
public import MandelbrotArea.StationaryIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A marked configuration at a singular multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ} {ρ σ L C : ℝ} {r₀ : ℕ → ℝ} {h l : ℕ} {η : ℝ}

/-- Data obtained from a single singularity of the marked system. The
index h is a mark at which the chosen frame is smallest. -/
public structure Sample where
  c : ℂ
  z : ℂ
  p : ℕ
  h : ℕ
  r : ℕ → ℝ
  b : ℕ → ℂ
  g : ℂ → ℂ
  H : ℂ → ℂ
  M : ℝ
  e : ExactMark c z p
  hp : 2 ≤ p
  lo : 1 < ‖mulAt c z p‖
  hi : ‖mulAt c z p‖ ≤ 2
  s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖
  fr : Frame c z p r
  stop : ¬ Frame c z p (fun i ↦ 2 * r i)
  hh : h < p
  small : ∀ i < p, r h ≤ r i
  u : Inverse c (2*p) (chart (point c z h) (r h)) g (ball 0 (1/16))
  base : g 0 = point c z h
  close : b p = b 0
  step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i
  inv : Invariant c z p (differential p (point c z) b)
  total : (∫ x, loss (differential p (point c z) b) x) ≤ 4*π*(‖mulAt c z p‖^4-1)
  prof : Profile (pull (differential p (point c z) b) (chart (point c z h) (r h))) H M

public theorem sample (e : ExactMark c z (n+1)) (lo : 1 < ‖mulAt c z (n+1)‖)
    (hi : ‖mulAt c z (n+1)‖ ≤ 2) (sing : ¬ Bijective (fderiv ℂ (cycleSystem n) (c,z))) :
    ∃ S : Sample, S.c = c ∧ S.z = z ∧ S.p = n+1 := by
  have nz := norm_pos_iff.mp (zero_lt_one.trans lo)
  have hp : 2 ≤ n+1 := by
    by_contra! sm
    have : n = 0 := by omega
    subst n
    obtain ⟨b,close,step,zero,_⟩ := witness e lo sing
    have l := step 0 (by omega)
    rw [Finset.sum_range_one] at zero
    rw [← close,zero,mul_zero,zero_add] at l
    have a : point c z 0 ≠ 0 := by
      intro d
      apply nz
      rw [mulAt_step,d,mul_zero,zero_mul]
    exact (one_div_ne_zero a) l.symm
  obtain ⟨b,close,step,inv,tot⟩ := invariant e lo sing
  obtain ⟨r,s,fr,stop⟩ := frame e hp nz
  obtain ⟨h,mem,m⟩ := Finset.exists_min_image (Finset.range (n+1)) r
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hh := Finset.mem_range.mp mem
  have small (i) (hi : i < n+1) := m i (Finset.mem_range.mpr hi)
  obtain ⟨g,u,base,_⟩ := principal e lo.le hi s fr hh
  obtain ⟨M,H,prof⟩ := profile e lo.le hi s fr close step hh small
  exact ⟨⟨c,z,n+1,h,r,b,g,H,M,e,hp,lo,hi,s,fr,stop,hh,small,u,base,close,step,inv,tot,prof⟩,
    rfl,rfl,rfl⟩

end

noncomputable section

public abbrev Sample.X (S : Sample) (i : ℕ) := point S.c S.z i
public abbrev Sample.μ (S : Sample) := mulAt S.c S.z S.p
public abbrev Sample.Q (S : Sample) := differential S.p S.X S.b
public abbrev Sample.f (S : Sample) := chart (S.X S.h) (S.r S.h)
public abbrev Sample.T (S : Sample) := coord (S.X S.h) (S.r S.h) ∘ S.g
public abbrev Sample.F (S : Sample) := (quad S.c)^[S.p]

namespace Sample

public lemma pos (S : Sample) : 0 < S.p := Nat.zero_lt_of_lt S.hh
public lemma rp (S : Sample) {j : ℕ} (hj : j < S.p) : 0 < S.r j := (S.fr j hj).1
public lemma mp (S : Sample) : 0 < S.M := zero_lt_one.trans_le S.prof.one

public lemma loss_zero {ι : Type*} {l : Filter ι} {A : ι → Sample}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) l (𝓝 1)) :
    Tendsto (fun i ↦ ∫ x, loss (A i).Q x) l (𝓝 0) := by
  have t : Tendsto (fun i ↦ 4*π*(‖(A i).μ‖^4-1)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 4*π)).mul ((mu.pow 4).sub (tendsto_const_nhds (x := 1)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ ↦ integral_nonneg (loss_nn _)) (fun i ↦ (A i).total)

end Sample

end
end MandelbrotArea.Periods.Stationary
