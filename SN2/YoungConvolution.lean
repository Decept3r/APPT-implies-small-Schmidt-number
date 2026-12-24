import SN2.YoungCentral
import Mathlib.Tactic.Group

/-! Turn the actual signed Leibniz/Wick permutation sum into the finite
Young central identity. All identities hold in an arbitrary additive group. -/
namespace SN2.YoungFinite
open Finset Equiv
variable {V : Type*} [AddCommGroup V] {r : ℕ}
def ConjPair (M : G r → G r → V) : Prop :=
  ∀ g k t, M (t*g*t⁻¹) (t*k*t⁻¹) = M g k

def altDiag (M : G r → G r → V) (g : G r) : V :=
  ∑ k : G r, (k.sign:ℤ) • M (k*g) k

theorem sign_conjugate (t k : G r) : (t*k*t⁻¹).sign=k.sign := by
  rw [map_mul,map_mul,map_inv]
  rw [mul_comm (Perm.sign t) (Perm.sign k), mul_assoc, mul_inv_cancel, mul_one]

theorem alt_conj (M : G r → G r → V) (hM : ConjPair M) (g t : G r) :
    altDiag M (t*g*t⁻¹) = altDiag M g := by
  unfold altDiag
  let e : G r ≃ G r := (MulAut.conj t).toEquiv
  rw [← Equiv.sum_comp e (fun k : G r => (k.sign:ℤ) • M (k * (t*g*t⁻¹)) k)]
  apply Finset.sum_congr rfl
  intro k _
  change (((t*k*t⁻¹).sign):ℤ) • M ((t*k*t⁻¹)*(t*g*t⁻¹)) (t*k*t⁻¹) = _
  rw [sign_conjugate,show (t*k*t⁻¹)*(t*g*t⁻¹)=t*(k*g)*t⁻¹ by group,hM]

theorem alt_pair (M : G r → G r → V) (a b : G r) :
    ∑ p : G r, (p.sign:ℤ) • M (p⁻¹*a) (p⁻¹*b) = (b.sign:ℤ) • altDiag M (b⁻¹*a) := by
  let e : G r ≃ G r := (Equiv.inv (G r)).trans (Equiv.mulLeft b)
  rw [← Equiv.sum_comp e (fun p : G r => (p.sign:ℤ) • M (p⁻¹*a) (p⁻¹*b))]
  simp only [altDiag,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (((b*k⁻¹).sign):ℤ) • M ((b*k⁻¹)⁻¹*a) ((b*k⁻¹)⁻¹*b) = _
  rw [show (b*k⁻¹)⁻¹*a=k*(b⁻¹*a) by group,show (b*k⁻¹)⁻¹*b=k by group,
      Equiv.Perm.sign_mul,Equiv.Perm.sign_inv,Units.val_mul,mul_smul]

def localSum (M : G r → G r → V) (s : Shape r) : V :=
  ∑ p : G r, (p.sign:ℤ) • ∑ a ∈ stab s.row, ∑ b ∈ stab s.col, M (p⁻¹*a) (p⁻¹*b)

theorem shifted_localSum (M : G r → G r → V) (hM : ConjPair M) (s : Shape r) :
  ((s.dim:ℤ)^2) • localSum M s = response s (altDiag M) := by
  unfold localSum response
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.smul_sum,alt_pair]
  have h := alt_conj M hM (b⁻¹*a) b
  rw [show b*(b⁻¹*a)*b⁻¹=a*b⁻¹ by group] at h
  rw [← h,mul_smul]

/-- The actual signed mixed-row/column Wick convolution, reduced to a
single antisymmetric diagonal functional. -/
theorem young_convolution (hr : 3 ≤ r) (hr' : r ≤ 5) (M : G r → G r → V) (hM : ConjPair M) :
    ((shapes r).map (fun s => ((s.dim:ℤ)^2) • localSum M s)).sum =
    (r.factorial:ℤ) • ∑ k : G r, (k.sign:ℤ) • M k k := by
  simpa only [shifted_localSum M hM,altDiag,mul_one] using
    young_class hr hr' (altDiag M) (alt_conj M hM)
end SN2.YoungFinite
