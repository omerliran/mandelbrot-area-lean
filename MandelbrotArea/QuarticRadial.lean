module

public import MandelbrotArea.QuarticPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The unweighted sum as one real quartic lattice sum

No Fourier projection, extraction of an imaginary part or difference
of lattice sums is necessary. One positive series gives the negative
of the whole sum. The generating function representation leaves the
numerical evaluation at the boundary open.
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic
noncomputable section


open Circuit.Test (join first last joined join_first join_last)
open ArithmeticTerm (truth digit Term)
open Atom (read)
variable {D n m s E v w u x y z b k : ℕ}

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {f : ℕ → ℕ} {a : ℝ}

public theorem space (f : ℕ → ℕ) : Room (LatticeTheta.digits f) := by
  intro n _
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : n-3 ≤ n+1)).trans (Nat.le_add_left _ _)

public theorem value (h : MapsRows f) (b : Below f a) (p : 1 < a) :
    HasSum (term (polynomial (digits_term h)) (1/4)) (a:ℂ) := by
  apply (series (digits_term h) (space f) (1/4)).mpr
  refine (Complex.hasSum_ofReal.mpr (digits_sum b p)).congr_fun ?_
  intro n
  unfold ArithmeticTerm.jump
  push_cast
  rw [div_pow,one_pow]
  ring


public structure Result (a : ℝ) where
  dim : ℕ
  poly : MvPolynomial (Fin dim) ℤ
  small : poly.totalDegree ≤ 4
  pos : ∀ x, 0 < evalZ poly x
  sum : HasSum (term poly (1/4)) (a:ℂ)

@[expose] public def bundle (h : MapsRows f) (b : Below f a) (p : 1 < a) : Result a where
  dim := size (2+(diagonal (digits_term h)).m)
  poly := polynomial (digits_term h)
  small := degree (digits_term h)
  pos := positive (digits_term h)
  sum := value h b p

@[expose] public def direct : Result (2 * volume.real attracting) :=
  bundle programDouble certified_double (by linarith [in_lower])

@[expose] public def Q := direct.poly
public theorem quartic : Q.totalDegree ≤ 4 ∧ ∀ x, 0 < evalZ Q x :=
  ⟨direct.small,direct.pos⟩

public theorem at_quarter : HasSum (term Q (1/4)) ((2 * volume.real attracting : ℝ):ℂ) :=
  direct.sum
public theorem radial :
    (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = -theta Q (1/4) := by
  have h := moment_zero
  simp only [moment,pow_zero,one_mul] at h
  rw [theta,at_quarter.tsum_eq,h]
  push_cast
  ring

public theorem attract : volume.real attracting = (theta Q (1/4)).re/2 := by
  rw [theta,at_quarter.tsum_eq,Complex.ofReal_re]
  ring

public theorem interior : (∑' q, volume.real (layer q)) = (theta Q (1/4)).re/2 := by
  rw [← attract,attracting,← Grid.sum_area]

public theorem lambert :
    Tendsto (fun x ↦ 2*L x - 4*L (x^2)) (𝓝[<] 1) (𝓝 ((theta Q (1/4)).re/2)) := by
  rw [← attract,attracting,← Grid.sum_area]
  exact lambert_endpoint

@[expose] public def directF : Result (128*F 1) :=
  bundle (f:=fun n ↦ 128 * countF n) (multiply_map programF 128)
    (by have q := certified_F.times 128; push_cast at q; exact q)
    (by linarith [F_lower])
@[expose] public def forF := directF.poly

public theorem direct_F : F 1 = (theta forF (1/4)).re/128 := by
  rw [theta,forF,directF.sum.tsum_eq,Complex.ofReal_re]
  ring

public theorem area : volume.real M = π*(1-(theta forF (1/4)).re/128) := by
  rw [← direct_F,area_endpoint]

end
end MandelbrotArea.LatticeTheta.Quartic
