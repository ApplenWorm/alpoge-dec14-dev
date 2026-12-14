import P.M32587

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)

namespace w112634

section w578633
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]

omit hp in
theorem w951467 (x : WittVector p B) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

def w132821 (n : ℕ) (x : WittVector p B) : WittVector p B :=
  WittVector.mk p fun i => x.coeff (i + n)

theorem w547671 (x : WittVector p B) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (w132821 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [w951467]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, w132821, WittVector.coeff_mk]
  · intro k
    rw [w951467]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

theorem w854782 [CharP B p] (t : B) (g : WittVector p B) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := w547671 g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [w951467]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * w132821 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (w132821 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, w132821,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

theorem w399452 {x y : WittVector p B} {n j : ℕ} (hj : j < n) :
    (WittVector.init n x + y).coeff j = (x + y).coeff j := by
  have h := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add (WittVector.init n x) y n)
  have h' := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add x y n)
  simp only [w951467, hj, ↓reduceIte, WittVector.init_init] at h h'
  rw [h, h']

theorem v467320 {G : Subring B} {x : WittVector p B} :
    x ∈ (WittVector.map (p := p) G.subtype).range ↔ ∀ j, x.coeff j ∈ G := by
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (y.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩

end w578633

section w924271
variable {σ B : Type} [CommRing B]

def w960450 (u : σ → B) : MvPolynomial σ B →+* MvPolynomial σ B :=
  eval₂Hom C fun v => C (u v) * X v

theorem w853307 (u : σ → B) (I : σ →₀ ℕ) (b : B) :
    w960450 u (monomial I b) = monomial I ((I.prod fun v e => u v ^ e) * b) := by
  rw [w960450, coe_eval₂Hom, eval₂_monomial]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  rw [monomial_eq, ← mul_assoc, ← map_mul, mul_comm b]

theorem w794535 (u : σ → B) (g : MvPolynomial σ B) (I : σ →₀ ℕ) :
    (w960450 u g).coeff I = (I.prod fun v e => u v ^ e) * g.coeff I := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial J b =>
    rw [w853307, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add g h hg hh => simp [hg, hh, mul_add]

theorem w996895 {α M : Type} [CommMonoid M] (I : α →₀ ℕ) (w : α → ℕ) (a : M) :
    (I.prod fun v e => (a ^ w v) ^ e) = a ^ Finsupp.weight w I := by
  simp only [← pow_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul, mul_comm]

end w924271

section Filtration
variable {R : Type} [CommRing R]

def w226569 (R : Type) [CommRing R] (D : ℤ) : AddSubgroup (LaurentPolynomial R) where
  carrier := {x | ∀ n, D < n → x.coeff n = 0}
  add_mem' {x y} hx hy n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    have h2 : y.coeff n = 0 := hy n hn
    simp [AddMonoidAlgebra.coeff_add, h1, h2]
  zero_mem' n _ := by simp
  neg_mem' {x} hx n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    simp [AddMonoidAlgebra.coeff_neg, h1]

theorem w881598 {D E : ℤ} {x y : LaurentPolynomial R} (hx : x ∈ w226569 R D)
    (hy : y ∈ w226569 R E) : x * y ∈ w226569 R (D + E) := by
  classical
  intro n hn
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset x y (Finsupp.mem_support_iff.2 h))
  have ha' : a ≤ D := not_lt.1 fun h' => Finsupp.mem_support_iff.1 ha (hx a h')
  have hb' : b ≤ E := not_lt.1 fun h' => Finsupp.mem_support_iff.1 hb (hy b h')
  omega

theorem w147588 {D E : ℤ} (h : D ≤ E) : w226569 R D ≤ w226569 R E :=
  fun _ hx n hn => hx n (lt_of_le_of_lt h hn)

theorem w716474 (r : R) : LaurentPolynomial.C r ∈ w226569 R 0 := by
  intro n hn
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (by omega)]

theorem w045947 (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial R) ∈
    w226569 R n := by
  intro j hj
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]

def v586479 {σ B : Type} [CommRing B] (F : AddSubgroup B) :
    AddSubgroup (MvPolynomial σ B) where
  carrier := {g | ∀ I, g.coeff I ∈ F}
  add_mem' hg hh I := by simpa using F.add_mem (hg I) (hh I)
  zero_mem' I := by simp
  neg_mem' hg I := by simpa using F.neg_mem (hg I)

variable {σ B : Type} [CommRing B]

theorem v433870 {F₁ F₂ F₃ : AddSubgroup B}
    (hF : ∀ x ∈ F₁, ∀ y ∈ F₂, x * y ∈ F₃) {g h : MvPolynomial σ B} (hg : g ∈ v586479 F₁)
    (hh : h ∈ v586479 F₂) : g * h ∈ v586479 F₃ := fun I => by
  classical
  rw [coeff_mul]
  exact sum_mem fun q _ => hF _ (hg _) _ (hh _)

theorem w415933 {F₁ F₂ : AddSubgroup B} (h : F₁ ≤ F₂) :
    (v586479 F₁ : AddSubgroup (MvPolynomial σ B)) ≤ v586479 F₂ :=
  fun _ hg I => h (hg I)

theorem v624167 {F : AddSubgroup B} {b : B} (hb : b ∈ F) :
    (C b : MvPolynomial σ B) ∈ v586479 F := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hb
  · exact F.zero_mem

theorem w160424 {F : AddSubgroup B} (h1 : (1 : B) ∈ F) (v : σ) :
    (X v : MvPolynomial σ B) ∈ v586479 F := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact h1
  · exact F.zero_mem

end Filtration

section Evaluation
variable {p : ℕ} [Fact p.Prime]

theorem w968919 {K A B ι : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {dep : ι → ℕ} (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap K B r)
    (z : w300491 p ι A) (Q : v129527 K dep) : φ (ev K dep z Q) = ev K dep (w300491.map φ z) Q := by
  simp only [ev, aeval_def, eval₂_comp_left]
  have h : φ.comp (algebraMap K A) = algebraMap K B := RingHom.ext hφ
  rw [h]
  congr 1

omit [Fact p.Prime] in
theorem w480998 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {z z' : w300491 p ι S} (h : ∀ l j, j < n + 1 → (z l).coeff j = (z' l).coeff j)
    (Q : v129527 K fun _ : ι => n + 1) : ev K _ z Q = ev K _ z' Q := by
  simp only [ev]
  congr 2
  funext v
  exact h _ _ v.2

def w061111 {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    v973332 fun _ : ι => n + 1 :=
  ⟨(l, j), h⟩

@[simp] theorem w375219 {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (w061111 n l j h).1.1 = l := rfl

@[simp] theorem w832147 {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (w061111 n l j h).1.2 = j := rfl

omit [Fact p.Prime] in
theorem w995281 {K ι : Type} [CommRing K] (n : ℕ) (l : ι) (j : ℕ) :
    (w317477 p (fun _ : ι => n + 1) K l).coeff j =
      if h : j < n + 1 then X (w061111 n l j h) else 0 := by
  unfold w317477
  rw [WittVector.coeff_mk]
  rfl

theorem w414309 {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : B →+* D)
    (g : A →+* B) (w : WittVector p A) :
    WittVector.map f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  ext j
  simp [WittVector.map_coeff]

end Evaluation

end w112634
end w439130.w078010
