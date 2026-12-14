module
public import P.M62172

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w557608
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def v910903 (l : ι) (k : ℕ) (h : k < dep l) : v973332 dep := ⟨(l, k), h⟩

theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun l => by simp [w731930]

theorem w466836 (I J : v174850 dep) : w731930 p (I + J) = w731930 p I + w731930 p J := funext fun l => by simp [w731930]

theorem w087714 (n : ℕ) (I : v174850 dep) : w731930 p (n • I) = n • w731930 p I := funext fun l => by simp [w731930]

theorem w122871 (v : v973332 dep) (s : ℕ) :
    w731930 p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [w731930, Finsupp.weight_single]
  · simp [w731930, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem w306171 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    w731930 p (Finsupp.single (v910903 l k h) s) = Pi.single l (s * p ^ k) :=
  w122871 (v910903 l k h) s

theorem w733312 (hp : 0 < p) {I : v174850 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ w731930 p I l := by
  obtain ⟨v, w573381⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [w466836, w122871, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def v463352 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (v129527 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (w731930 p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, w279171]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : w731930 p x.1 + w731930 p x.2 = w731930 p I := by
      rw [← w466836, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem w646861 {J : v174850 dep} {a : A} (ha : a ∈ Φ (w731930 p J)) :
    monomial J a ∈ v463352 p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def w621815 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem w788518 (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (w621815 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [w621815, w621815, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (w621815 w₀ ν) := w788518 w₀ ν

omit [DecidableEq ι] in
theorem w549754 {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ w621815 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold w621815 at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem w419090 (v : v973332 dep) (P Q : v129527 A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : v129527 A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem w327219 {β : Type} (v : v973332 dep) (s : Finset β) {f : β → v129527 A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, w419090, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def w203552 : Submonoid (v129527 A dep) where
  carrier := {T | w190906 p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem w383535 {T : v129527 A dep} : T ∈ w203552 p dep A ↔ w190906 p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : v129527 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem w235538 (T : v129527 A dep) (I : v174850 dep) : T.coeff I ∈ w322549 p K T (w731930 p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem w706110 (h : w190906 p T) : SetLike.GradedMonoid (w322549 p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, w279171] using w235538 (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.v681293 K hx hy

theorem w955768 (hp : (p : A) = 0) (h : w190906 p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (v910903 l k hk) 1) = T.coeff (Finsupp.single (v910903 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (v910903 l k (by omega)) 1) ^ p := (h.v692861 hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem w223392 (hp : (p : A) = 0) (h : w190906 p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (v910903 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← w955768 hp h l h0 k (by omega)]
  exact h.w802741 hp (v910903 l k (by omega)) hk one_ne_zero

end w357961.w560388.w846893.w557608
