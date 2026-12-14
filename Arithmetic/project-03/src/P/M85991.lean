module
public import P.M93135
public import P.M88644
public import P.M35996

@[expose] public section

noncomputable section

namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655
open Fintype (card)

section Laws
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem w586498 (h : g ≤ g') (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w231464 : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w002415 : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow

private theorem w721313 (hg : 1 ≤ g) (i : σ) : v992012 g (X i : MvPolynomial σ ℤ) :=
  w586498 hg ((w951798 σ σ g g 0 0).2.2.1 i)

private theorem w480969 (hP : v992012 g P) : v992012 g (-P) :=
  (w951798 σ σ g g P P).2.2.2.2.1 hP

private theorem w248387 (hP : v992012 g P) (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w266155 (hP : v992012 g P) (k : ℕ) : v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem w903527 (f : σ → τ) (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w459499 (hP : v992012 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w951798 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem w418337 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (g + s.card) (∑ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem w524220 (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, v992012 g (f i)) : v992012 (s.card * g) (∏ i ∈ s, f i) :=
  ((w951798 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2

end Laws

section w238929
variable {σ τ : Type}

private theorem w008342 {b : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 b ν) : w596923 (2 * b) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ ν.natDegree
  · have hC : v992012 b (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) :=
      (w951798 σ σ b b 0 0).2.2.2.1 _ (by
        rw [Int.natAbs_natCast]; exact (hk.trans h.1).trans Nat.lt_two_pow_self.le)
    simpa [two_mul] using w248387 (h.2 (k + 1)) hC
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact w231464

private theorem w878092 {b : ℕ} {r : MvPolynomial σ ℤ} (hb : 1 ≤ b) (hr : v992012 b r) :
    w596923 b (Polynomial.X - Polynomial.C r) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le r).trans hb, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using w480969 hr
  · simpa using (w002415 : v992012 b (1 : MvPolynomial σ ℤ))
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using
      (w231464 : v992012 b (0 : MvPolynomial σ ℤ))

private theorem w932393 {ι : Type} {b : ℕ} {ν : Polynomial (MvPolynomial τ ℤ)}
    (hν : w596923 b ν) {a : τ → MvPolynomial ι ℤ} (ha : ∀ i, v992012 b (a i))
    {y : MvPolynomial ι ℤ} (hy : v992012 b y) : v992012 ((b + 2) ^ 3) (w157710 a y ν) := by
  unfold w157710
  rw [Polynomial.eval₂_eq_sum_range]
  refine w586498 ?_ (w418337 _ _ fun k hk =>
    w586498 (g' := b + b * b + b * b) ?_ (w248387 (w459499 (hν.2 k) a ha)
      (w266155 hy k)))
  · have := hν.1
    simp only [Finset.card_range]
    nlinarith
  · have := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_succ hν.1)
    have : k * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega

private theorem w519029 {ι R : Type} [CommRing R] (x : ι → R) (a : τ → MvPolynomial ι ℤ)
    (y : MvPolynomial ι ℤ) (ν : Polynomial (MvPolynomial τ ℤ)) :
    aeval x (w157710 a y ν) = w157710 (fun i => aeval x (a i)) (aeval x y) ν := by
  unfold w157710
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  ext <;> simp

private theorem w730210 {R : Type} [CommRing R] (w : τ → R) (z : R) (r : ℕ)
    (χ : Polynomial (MvPolynomial τ ℤ)) :
    w157710 w z (Polynomial.X ^ r * χ) = z ^ r * w157710 w z χ := by
  simp [w157710]

private theorem w869087 {R : Type} [CommRing R] [IsDomain R] (p : Polynomial R)
    (hp : p ≠ 0) :
    ∃ p' : Polynomial R, p = Polynomial.X ^ p.natTrailingDegree * p' ∧ p'.coeff 0 ≠ 0 ∧
      p'.natDegree ≤ p.natDegree ∧ ∀ k, p'.coeff k = p.coeff (k + p.natTrailingDegree) := by
  set r := p.natTrailingDegree
  obtain ⟨p', hp'⟩ := Polynomial.X_pow_dvd_iff.2 fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := p) hd
  have hc : ∀ k, p'.coeff k = p.coeff (k + r) := fun k => by
    rw [hp', Polynomial.coeff_X_pow_mul]
  have h0 : p' ≠ 0 := by rintro rfl; exact hp (by simpa using hp')
  refine ⟨p', hp', ?_, ?_, hc⟩
  · rw [hc, zero_add]
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp
  · conv_rhs => rw [hp']
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h0]
    omega

end w238929

theorem w885240 : w841490 := by
  intro G G' hG w437969 w912555 w614938 ι F _ _ _ _ g S D t T hι hS hD hSt w378312 w432456
  classical
  set w : T → F := fun i => t i
  choose ν w671714 w713990 w911720 w935400 w094888 using fun l : {l // l ∉ T} => w912555 T F g w (t l) (w432456 l.1 l.2)
  have hlc : ∀ l, (ν l).leadingCoeff ≠ 0 := fun l h => w911720 l (by rw [h, map_zero])
  obtain ⟨s, hs, hsS⟩ := w614938 ι g hι
  set Q := s.filter (· ∈ S)
  have w403273 : ∀ q, q ∈ S → q ∈ Q := fun q h => Finset.mem_filter.2 ⟨hsS q (hS q h), h⟩
  let split : ι → {l // l ∉ T} ⊕ T := fun l => if h : l ∈ T then .inr ⟨l, h⟩ else .inl ⟨l, h⟩
  have hsplit : ∀ {R : Type} (x : ι → R),
      Sum.elim (fun l : {l // l ∉ T} => x l) (fun i : T => x i) ∘ split = x := by
    intro R x; funext l; simp only [Function.comp, split]; split_ifs <;> rfl
  have w839725 : g ≤ G g := (hG.1.v269580 g).le
  have hβ : card {l // l ∉ T} ≤ g := (Fintype.card_subtype_le _).trans hι
  choose χ e w742592 w559464 w712017 using fun q : Q => w437969 T {l // l ∉ T} (G g) ν
    (Polynomial.X - Polynomial.C (rename split q.1)) (hβ.trans w839725) (fun l => ⟨w671714 l, w713990 l⟩)
    (w878092 (by have := hG.1.v269580 g; omega)
      (w586498 w839725 (w903527 split (hS q.1 (Finset.mem_filter.1 q.2).2))))
    (Polynomial.monic_X_sub_C _)
  have w549795 : ∀ q, χ q ≠ 0 := fun q h => by
    have := w559464 q
    rw [h, Polynomial.leadingCoeff_zero] at this
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hlc l) this.symm
  choose χ' w773950 w338120 w725493 w966951 using fun q => w869087 (χ q) (w549795 q)
  by_cases hex : ∃ q, aeval w ((χ' q).coeff 0) = 0
  · obtain ⟨q, hq⟩ := hex
    refine .inr ⟨_, w338120 q, w586498 (hG.le (i := 2) le_rfl (by norm_num)) ?_, hq⟩
    rw [w966951]
    exact (w742592 q).2 _
  simp only [not_exists] at hex
  have hrel : ∀ {R : Type} [CommRing R] (x : ι → R) (l : {l // l ∉ T}),
      aeval x (w157710 (fun i : T => X i.1) (X l.1) (ν l)) =
        w157710 (fun i : T => x i) (x l) (ν l) :=
    fun x l => by rw [w519029]; simp only [aeval_X]
  let f : Q → MvPolynomial ι ℤ := fun q => w157710 (fun i : T => X i.1) q.1 (χ' q)
  let w727538 : v810778 ι := ⟨T, ν, 0⟩
  refine .inl ⟨⟨T, ν, D * w727538.lead * w727538.v511422 * ∏ q, f q⟩, ?_, ?_⟩
  · have w633919 : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
    refine ⟨hG.le (i := 0) hι (by norm_num), fun l => ⟨(w671714 l).1.trans w633919,
      fun k => w586498 w633919 ((w671714 l).2 k)⟩, w713990, ?_, (dvd_mul_left _ _).mul_right _,
      ((dvd_mul_left _ _).mul_right _).mul_right _⟩
    have h1 : 1 ≤ 2 * G g := by have := hG.1.v269580 g; omega
    have h2 : g ≤ G (G g) := w839725.trans (hG.1.v269580 _).le
    have hlead : v992012 (card {l // l ∉ T} * G g) w727538.lead := by
      have := w524220 Finset.univ _ fun l _ =>
        w903527 Subtype.val ((w671714 l).2 (ν l).natDegree)
      rwa [Finset.card_univ] at this
    have w083319 : v992012 (card {l // l ∉ T} * (2 * G g + 2) ^ 3) w727538.v511422 := by
      have := w524220 Finset.univ _ fun l _ =>
        w932393 (w008342 (w671714 l)) (fun i => w721313 (σ := ι) h1 i.1)
          (w721313 h1 l.1)
      rwa [Finset.card_univ] at this
    have w728137 : v992012 (Q.card * (G (G g) + 2) ^ 3) (∏ q, f q) := by
      have := w524220 Finset.univ f fun q _ => w932393
        ⟨(w725493 q).trans (w742592 q).1, fun k => by rw [w966951]; exact (w742592 q).2 _⟩
        (fun i => w721313 (σ := ι) (by have := hG.1.v269580 (G g); omega) i.1)
        (w586498 h2 (hS q.1 (Finset.mem_filter.1 q.2).2))
      rwa [Finset.card_univ, Fintype.card_coe] at this
    refine w586498 (hG.le (i := 5) ?_ (by norm_num))
      (w248387 (w248387 (w248387 hD hlead) w083319) w728137)
    set K := G^[3] g
    have w850987 := hG.1.w397981 g
    have hA : (2 * G g + 2) ^ 3 ≤ K := hG.1.w738684 (i := 2)
      (by have : G g + G g ≤ G^[2] g := hG.1.v707039 (i := 1) le_rfl le_rfl; omega)
      (by omega)
    have hB : (G (G g) + 2) ^ 3 ≤ K := hG.1.w738684 (i := 2) le_rfl (by omega)
    have w333139 : g ≤ K := hG.1.w016201 3 g
    have hGK : G g ≤ K := hG.1.w324033 (i := 1) (by norm_num) le_rfl
    have w375737 : Q.card ≤ K := (Finset.card_filter_le _ _).trans (hs.trans hGK)
    have w854993 : 4 * (K * K) ≤ G^[5] g :=
      hG.1.v904578 (hG.1.up (le_trans (by norm_num) w850987) (by norm_num)) (hG.1.v904578 le_rfl le_rfl)
    have := Nat.le_mul_self K
    have := Nat.mul_le_mul (hβ.trans w333139) hGK
    have := Nat.mul_le_mul (hβ.trans w333139) hA
    have := Nat.mul_le_mul w375737 hB
    omega
  · refine ⟨?_, ?_, ((dvd_mul_right D _).mul_right _).mul_right _, ?_⟩
    · rintro _ ⟨l, rfl⟩
      exact (hrel t l).trans (w935400 l)
    · simp only [map_mul]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero w378312 ?_) ?_) ?_
      · change aeval t (∏ l, rename Subtype.val (ν l).leadingCoeff) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [aeval_rename]; exact w911720 l
      · change aeval t (∏ l, w157710 (fun i : T => X i.1) (X l.1)
          (Polynomial.derivative (ν l))) ≠ 0
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.2 fun l _ => by
          rw [w519029]; simpa only [aeval_X] using w094888 l
      · rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun q _ => ?_
        change aeval t (w157710 _ q.1 (χ' q)) ≠ 0
        rw [w519029, hSt q.1 (Finset.mem_filter.1 q.2).2]
        simp only [aeval_X]
        rw [w157710, Polynomial.eval₂_at_zero]
        exact hex q
    · intro R _ _ x hx hE q hq
      let q' : Q := ⟨q, w403273 q hq⟩
      rw [map_mul, map_prod] at hE
      have hf := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hE) q' (Finset.mem_univ _)
      have hz := w712017 q' R (fun i : T => x i) (fun l => x l) (aeval x q)
        (fun l => (hrel x l).symm.trans (hx _ ⟨l, rfl⟩)) (by
          simp only [w157710, AlgHom.toRingHom_eq_coe, Polynomial.eval₂_sub, Polynomial.eval₂_X,
            Polynomial.eval₂_C, RingHom.coe_coe, aeval_rename, hsplit]
          exact sub_self _)
      rw [w773950 q', w730210] at hz
      rw [w519029] at hf
      simp only [aeval_X] at hf
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_right hf)

end w439130.w250134.w618655
