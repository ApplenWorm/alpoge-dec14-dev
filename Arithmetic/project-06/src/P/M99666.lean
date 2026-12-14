module
public import P.M62172

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w557608
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def v910903 (l : ι) (k : ℕ) (h : k < dep l) : v973332 dep := ⟨(l, k), h⟩

theorem w279171 : w731930 p (0 : v174850 dep) = 0 := funext fun _ => map_zero _

theorem w466836 (I J : v174850 dep) : w731930 p (I + J) = w731930 p I + w731930 p J := funext fun _ => map_add _ _ _

theorem w087714 (n : ℕ) (I : v174850 dep) : w731930 p (n • I) = n • w731930 p I := funext fun _ => map_nsmul _ _ _

theorem w122871 (v : v973332 dep) (s : ℕ) : w731930 p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [w731930, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem w306171 (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    w731930 p (Finsupp.single (v910903 l k h) s) = Pi.single l (s * p ^ k) :=
  w122871 _ _

theorem w733312 (hp : 0 < p) {I : v174850 dep} (hI : I ≠ 0) : ∃ l, 1 ≤ w731930 p I l := by
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 w573381))
  refine ⟨v.1.1, ?_⟩
  rw [← e, w466836, w122871, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def v463352 (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (v129527 A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (w731930 p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, w279171]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, w466836]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem w646861 {J : v174850 dep} {a : A} (ha : a ∈ Φ (w731930 p J)) : monomial J a ∈ v463352 p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def w621815 (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem w788518 (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (w621815 w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [w621815, w621815, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (w621815 w₀ ν) := w788518 w₀ ν

omit [DecidableEq ι] in
theorem w549754 {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ w621815 w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : w621815 w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : w621815 w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem w419090 (v : v973332 dep) (P Q : v129527 A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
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
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, w419090, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def w203552 : Submonoid (v129527 A dep) where
  carrier := {T | w190906 p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem w383535 {T : v129527 A dep} : T ∈ w203552 p dep A ↔ w190906 p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : v129527 A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem w235538 (T : v129527 A dep) (I : v174850 dep) : T.coeff I ∈ w322549 p K T (w731930 p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem w706110 (h : w190906 p T) : SetLike.GradedMonoid (w322549 p K T) where
  one_mem := by
    have := w235538 (p := p) K T 0
    rwa [w279171, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.v681293 K hx hy

theorem w955768 (hp : (p : A) = 0) (h : w190906 p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (v910903 l k hk) 1) = T.coeff (Finsupp.single (v910903 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.v692861 hp l k 1 hk).symm

theorem w223392 (hp : (p : A) = 0) (h : w190906 p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (v910903 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.w802741 hp (v910903 l k (by omega)) hk.symm one_ne_zero
  rw [w955768 hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end w357961.w560388.w846893.w557608
