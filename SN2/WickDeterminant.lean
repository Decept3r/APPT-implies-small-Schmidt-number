import SN2.WickIndex

/-! The direct Leibniz expansion of a sampled local orbit determinant. The
quadrature law is finite and nonnegative on every single sample, and the
result is the actual signed sum over permutations of the board slots. -/
noncomputable section
namespace SN2.Wick
open Matrix Finset
open scoped Matrix
variable {I J κ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {m n r : ℕ}

def avg (κ : Type) [Fintype κ] [DecidableEq κ] (f : (κ → Atom) → ℂ) : ℂ :=
  ∑ a, (jointWeight a:ℂ)*f a

theorem avg_sum [Fintype κ] [DecidableEq κ] {K : Type} [Fintype K] (f : K → (κ → Atom) → ℂ) :
    avg κ (fun a => ∑ i, f i a) = ∑ i, avg κ (f i) := by
  simp only [avg,Finset.mul_sum]; rw [Finset.sum_comm]

theorem avg_const_mul [Fintype κ] [DecidableEq κ] (c : ℂ) (f : (κ → Atom) → ℂ) :
    avg κ (fun a => c*f a) = c*avg κ f := by
  simp only [avg,Finset.mul_sum]; apply sum_congr rfl; intro a _; ring

theorem avg_wick [Fintype κ] [DecidableEq κ] (x y : J → κ) (hb : Fintype.card J ≤ 5) :
    avg κ (fun a => (∏ j, point (a (x j))) * ∏ j, star (point (a (y j)))) =
      ∑ e : Equiv.Perm J, if ∀ j, y (e j)=x j then 1 else 0 := by
  classical
  simp only [avg,← mul_assoc,coord_wick x y hb]
  simp [Fintype.card_subtype]

def detTerm (W : Matrix I I ℂ) (L : Matrix I J ℂ)
    (σ : Equiv.Perm J) (x y : J → I) : ℂ :=
      (∏ i, W (x i) (y i)) * (∏ i, L (y i) i) * (∏ i, star (L (x i) (σ i)))

theorem det_factor (W : Matrix I I ℂ) (L : Matrix I J ℂ) :
    (Lᴴ * W * L).det = ∑ σ : Equiv.Perm J, ((σ.sign:ℤ):ℂ) *
      ∑ x : J → I, ∑ y : J → I, detTerm W L σ x y := by
  classical
  rw [det_apply']
  apply sum_congr rfl; intro σ _
  congr 1
  have ent (i : J) : (Lᴴ*W*L) (σ i) i =
      ∑ a : I, ∑ b : I, W a b * L b i * star (L a (σ i)) := by
    simp only [mul_apply,conjTranspose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  simp_rw [ent]
  rw [Fintype.prod_sum (fun (i : J) (a : I) => ∑ b : I, W a b * L b i * star (L a (σ i)))]
  apply sum_congr rfl; intro x _
  rw [Fintype.prod_sum (fun (i : J) (b : I) => W (x i) b * L b i * star (L (x i) (σ i)))]
  simp [detTerm,Finset.prod_mul_distrib]

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
abbrev AKey (m : ℕ) (K : Type) := Fin m × K
def sampled (row : J → R) (col : J → C) (a : AKey m R → Atom) (b : AKey n C → Atom) :
    Matrix (Space m n) J ℂ := fun p i => point (a (p.1,row i))*point (b (p.2,col i))

def wordFactor [Fintype κ] (u v : J → κ) (a : κ → Atom) : ℂ :=
  (∏ j, point (a (u j))) * ∏ j, star (point (a (v j)))

theorem avg_word [Fintype κ] [DecidableEq κ] (u v : J → κ) (hb : Fintype.card J ≤ 5) :
    avg κ (wordFactor u v) = ∑ e : Equiv.Perm J, if ∀ i, v (e i)=u i then 1 else 0 :=
  avg_wick u v hb

def preMoment (W : Op m n) (row : J → R) (col : J → C) (σ : Equiv.Perm J)
    (x y : J → Space m n) :=
      (∏ i, W (x i) (y i)) *
      (∑ e : Equiv.Perm J, if ∀ i, ((x (e i)).1, row (σ (e i)))=((y i).1,row i)
        then (1:ℂ) else 0) *
      (∑ f : Equiv.Perm J, if ∀ i, ((x (f i)).2, col (σ (f i)))=((y i).2,col i)
        then (1:ℂ) else 0)

theorem avg_detTerm (W : Op m n) (row : J → R) (col : J → C) (σ : Equiv.Perm J)
    (x y : J → Space m n) (hb : Fintype.card J ≤ 5) :
    avg (AKey m R) (fun a => avg (AKey n C) (fun b => detTerm W (sampled row col a b) σ x y)) =
      preMoment W row col σ x y := by
  let ua (i : J) := ((y i).1,row i)
  let va (i : J) := ((x i).1,row (σ i))
  let ub (i : J) := ((y i).2,col i)
  let vb (i : J) := ((x i).2,col (σ i))
  let z := ∏ i, W (x i) (y i)
  have fac (a : AKey m R → Atom) (b : AKey n C → Atom) :
      detTerm W (sampled row col a b) σ x y =
        (z * wordFactor ua va a) * wordFactor ub vb b := by
    simp only [detTerm,sampled,wordFactor,ua,va,ub,vb,z,star_mul',Finset.prod_mul_distrib]
    ring
  have both (a : AKey m R → Atom) : avg (AKey n C)
      (fun b => detTerm W (sampled row col a b) σ x y) =
      (z * avg (AKey n C) (wordFactor ub vb)) * wordFactor ua va a := by
    simp_rw [fac]
    rw [avg_const_mul]; ring
  simp_rw [both]
  rw [avg_const_mul]
  rw [avg_word ub vb hb,avg_word ua va hb]
  simp only [preMoment,z,ua,va,ub,vb]
  ring

theorem finite_orbit_det (W : Op m n) (row : J → R) (col : J → C)
    (hb : Fintype.card J ≤ 5) :
    avg (AKey m R) (fun a => avg (AKey n C) (fun b =>
      ((sampled row col a b)ᴴ * W * sampled row col a b).det)) =
      ∑ σ : Equiv.Perm J, ((σ.sign:ℤ):ℂ) * ∑ x : J → Space m n, ∑ y, preMoment W row col σ x y := by
  simp_rw [det_factor]
  simp only [avg_sum,avg_const_mul,avg_detTerm W row col _ _ _ hb]

end SN2.Wick
