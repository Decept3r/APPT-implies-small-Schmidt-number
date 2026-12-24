import SN2.PrincipalMinors
import SN2.WeightedTrace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact native rational data and the spectral tests in manuscript Example 14. -/
namespace SN2.Ex14
open Matrix Finset SN2.Polar
open scoped ComplexOrder MatrixOrder
abbrev K := Space 3 3
abbrev QMat := Matrix K K ℚ
def Fq : QMat := fun i j => if i.1.val<2 ∧ i.2.val<2 ∧ j=(i.2,i.1) then 1 else 0
def Pq : QMat := diagonal (fun i => if i.1.val<2 ∧ i.2.val<2 then 1 else 0)
def Rq : QMat := diagonal (fun i => if i=(0,1) then 1 else 0)
def W1q : QMat := (1/12:ℚ) • (Fq+2 • (1-Pq))
def W2q : QMat := (1/8:ℚ) • (Pq+2 • Fq)
def a : K := (0,1)
def b : K := (1,0)
def Hq : QMat := fun i j => if (i=a ∧ j=b) ∨ (i=b ∧ j=a) then 1
  else if i=j then (if i=b then -1 else 1) else 0
def Hinv : QMat := fun i j => if j=a ∨ j=b then Hq i j/2 else Hq i j
def d1 (i : K) : ℚ := if i=b then -1/12 else if i.1.val<2 ∧ i.2.val<2 then 1/12 else 2/12
def d2 (i : K) : ℚ := if i=b then -1/8 else if i.1.val<2 ∧ i.2.val<2 then 3/8 else 0

local instance : DecidableEq QMat := inferInstanceAs (DecidableEq (K → K → ℚ))
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048
theorem qdata : Fq*Fq=Pq ∧ Pq*Fq=Fq ∧ Fq*Pq=Fq ∧ Pq*Pq=Pq ∧ Rq*Rq=Rq ∧
    W1q.transpose=W1q ∧ W2q.transpose=W2q ∧ Fq.transpose=Fq ∧ Rq.transpose=Rq ∧
    W1q.trace=1 ∧ W2q.trace=1 ∧ Hq*Hinv=1 ∧ Hinv*Hq=1 ∧
    W1q*Hq=Hq*diagonal d1 ∧ W2q*Hq=Hq*diagonal d2 ∧
    3 • W2q-4 • (W2q*W2q)=(1/16:ℚ) • (Pq+8 • Fq) ∧
    (W1q*(Rq*Rq)).trace=0 ∧
    (Rq*W1q).transpose*(Rq*W1q)=(1/144:ℚ) • diagonal (fun i => if i=b then 1 else 0) := by
  decide +kernel

def ratElem (d : K → ℚ) (r : ℕ) : ℚ := ∑ s ∈ (univ : Finset K).powersetCard r, ∏ i ∈ s, d i

theorem qelem : ratElem d1 0=1 ∧ ratElem d1 1=12/12 ∧ ratElem d1 2=60/12^2 ∧
    ratElem d1 3=158/12^3 ∧ ratElem d1 4=219/12^4 ∧ ratElem d1 5=102/12^5 ∧
    ratElem d2 4= -27/8^4 := by decide +kernel

def EqRoot : QMat := (1/12:ℚ) • diagonal (fun i => if i=b then 1 else 0)
theorem exact_root : (Rq*W1q).transpose*(Rq*W1q)=EqRoot*EqRoot ∧ EqRoot.trace=1/12 ∧ W2q*Pq=W2q := by
  decide +kernel

noncomputable section
abbrev emb : QMat →+* Op 3 3 := (Rat.castHom ℂ).mapMatrix
def W₁ := emb W1q
def W₂ := emb W2q
def F := emb Fq
def P := emb Pq
def R := emb Rq

theorem emb_transpose (T : QMat) : (emb T)ᴴ=emb T.transpose := by
  ext i j
  simp [emb,RingHom.mapMatrix_apply,conjTranspose_apply,Matrix.map_apply]
theorem herms : W₁.IsHermitian ∧ W₂.IsHermitian ∧ R.IsHermitian ∧ F.IsHermitian := by
  obtain ⟨_,_,_,_,_,h1,h2,h3,h4,_⟩ := qdata
  exact ⟨(emb_transpose _).trans (congrArg emb h1),(emb_transpose _).trans (congrArg emb h2),
    (emb_transpose _).trans (congrArg emb h4),(emb_transpose _).trans (congrArg emb h3)⟩
theorem emb_trace (T : QMat) : (emb T).trace=(T.trace:ℂ) := by
  simp [emb,RingHom.mapMatrix_apply,Matrix.trace,Matrix.map_apply]

theorem traces : W₁.trace=1 ∧ W₂.trace=1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,_⟩ := qdata
  exact ⟨(emb_trace _).trans (by rw [h1]; norm_num),(emb_trace _).trans (by rw [h2]; norm_num)⟩
end
end SN2.Ex14
