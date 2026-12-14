module
public import P.M00850

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

abbrev w096319 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev w244453 (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def v556251 (P : w096319 ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def w818322 (E : w244453 ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem w359670 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem w405038 {P : w096319 ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : v556251 P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace w818322

variable {E E' : w244453 ι}

theorem v910903 (l : ι) : w818322 fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : w818322 (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem v122109 : w818322 (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem w822601 : w818322 (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem w063560 : w818322 (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : w818322 E) (h' : w818322 E') : w818322 fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem v121055 (h : w818322 E) (h' : w818322 E') : w818322 fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : w818322 E) (h' : w818322 E') : w818322 fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : w818322 E) (n : ℕ) : w818322 fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem v078602 {α : Type} (s : Finset α) {E : α → w244453 ι} (h : ∀ a ∈ s, w818322 (E a)) :
    w818322 fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem v227210 {α : Type} (s : Finset α) {E : α → w244453 ι} (h : ∀ a ∈ s, w818322 (E a)) :
    w818322 fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem v367928 (h : w818322 E) : w818322 fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem w295056 (h : w818322 E) : w818322 fun R _ x => w439130.w250134.w295056 (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, w959459]

theorem w076590 (h : w818322 E) (h' : w818322 E') : w818322 fun R _ x => w439130.w250134.w076590 (E R x) (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, w865950]

theorem w134753 {E'' : w244453 ι} (h : w818322 E) (h' : w818322 E') (h'' : w818322 E'') :
    w818322 fun R _ x => w439130.w250134.w134753 (E R x) (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, w206193]

theorem v439107 (h : w818322 E) (h' : w818322 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    w818322 fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem v924188 (h : w818322 E) (h' : w818322 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    w818322 fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem w061227 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : w818322 E) : w818322 fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, w061227]

theorem w755682 (h : w818322 E) (j : ℕ) : w818322 fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : w818322 E) (i j : ℕ) : w818322 fun R _ x => C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem w548488 {d : ℕ} (l : v126896 d → ι) : w818322 fun _ _ x => w439130.w250134.w548488 fun q => x (l q) := by
  intro R S _ _ f x
  exact w104757 f _

theorem w332808 {d : ℕ} (l : v126896 d → ι) :
    w818322 fun _ _ x => w439130.w250134.w332808 fun q => x (l q) := by
  intro R S _ _ f x
  exact w004193 f _

theorem w460232 (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    w818322 (ι := ι) fun R _ _ => w439130.w250134.w460232 R n a := by
  intro R S _ _ f x
  simp [w439130.w250134.w460232, Polynomial.map_monomial]

theorem comp (h : w818322 E) (j : ι → ι') : w818322 fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem w646819 (h : w818322 E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end w818322

namespace v556251

variable {P Q : w096319 ι} {E E' : w244453 ι}

theorem congr (h : v556251 P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ Q R x) : v556251 Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem v500185 (h : w818322 E) : v556251 fun R _ x => E R x = 0 := by
  refine w405038 (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.w646819 R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : w818322 E) (h' : w818322 E') : v556251 fun R _ x => E R x = E' R x :=
  (v500185 (h.v121055 h')).congr fun _ _ _ => sub_eq_zero

theorem v912193 (q q' : MvPolynomial ι ℤ) :
    v556251 fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  w405038 {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem v375454 (h : w818322 E) (h' : w818322 E') (hm : ∀ (R : Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    v556251 fun R _ x => E R x ∣ E' R x :=
  (v500185 (h'.v439107 h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem v873474 (h : v556251 P) (h' : v556251 Q) : v556251 fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, w513829⟩ := h'
  refine w405038 ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, w513829 R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → w096319 ι} (h : ∀ a, v556251 (P a)) : v556251 fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine w405038 (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : v556251 P) (j : ι → ι') : v556251 fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine w405038 (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : v556251 P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← w359670, (hI R x).mp hx q hq, map_zero]

theorem w164136 (h : v556251 P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [w359670]
  exact (hI (S o) _).mp (hx o) q hq

theorem v715624 {α : Type} [DecidableEq α] {d : ℕ} (l : α → v126896 d → ι) {v : α → w244453 ι}
    (h : ∀ a, w818322 (v a)) : v556251 fun R _ x => w693289 (fun a q => x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : w818322 fun R _ x =>
      ∑ q : v126896 d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    w818322.v078602 _ fun q _ => (w818322.v910903 _).mul ((h b).coeff _ _)
  refine (eq hE (w818322.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end v556251

end w439130.w250134
