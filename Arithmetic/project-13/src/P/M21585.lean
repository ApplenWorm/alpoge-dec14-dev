import P.M72512

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.w966260.Core (w647678)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w424896

section w143869
variable {p m Γ : ℕ} {κ S : Type} [CommRing S]

def w206551 (p m Γ : ℕ) (κ S : Type) [CommRing S] (B : ℕ) :
    Ideal (v129527 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | B ≤ index p m Γ a})

lemma w601007 {B : ℕ} {P : v129527 S fun _ : κ => m + 1} :
    P ∈ w206551 p m Γ κ S B ↔ ∀ a ∈ P.support, B ≤ index p m Γ a := by
  unfold w206551
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine le_trans hb ?_
  unfold index
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

lemma w483777 {B : ℕ} {P : v129527 S fun _ : κ => m + 1}
    (hP : P ∈ w206551 p m Γ κ S B) {I : v174850 fun _ : κ => m + 1} (hI : index p m Γ I < B) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (w601007.mp hP I (mem_support_iff.mpr h)) (not_le.mpr hI)

lemma w598268 (a b : v174850 fun _ : κ => m + 1) :
    index p m Γ (a + b) = index p m Γ a + index p m Γ b := by
  unfold index; rw [map_add]

lemma v226432 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {a : v174850 fun _ : κ => m + 1}
    (ha : a ≠ 0) : 0 < index p m Γ a := by
  obtain ⟨v, w573381⟩ := Finsupp.ne_iff.mp ha
  unfold index
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun v => a v • (p ^ v.1.2 * (Γ - 2 * v.1.2))) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr w573381))
  have h2 : v.1.2 < m + 1 := v.2
  have : 0 < Γ - 2 * v.1.2 := by omega
  have hv' : a v ≠ 0 := by simpa using w573381
  exact Nat.mul_pos (Nat.pos_of_ne_zero hv')
    (Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) this)

def w604338 (p m Γ : ℕ) {κ S : Type} [CommRing S] (w : ℕ) (P : v129527 S fun _ : κ => m + 1) :
    Prop :=
  ∀ a ∈ P.support, w ≤ index p m Γ a

lemma w604338.mul {a b : ℕ} {P P' : v129527 S fun _ : κ => m + 1}
    (hP : w604338 p m Γ a P) (hP' : w604338 p m Γ b P') :
        w604338 p m Γ (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [w598268]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma w604338.pow {a : ℕ} {P : v129527 S fun _ : κ => m + 1} (hP : w604338 p m Γ a P)
    (n : ℕ) : w604338 p m Γ (n * a) (P ^ n) := by
  induction n with
  | zero =>
    intro c hc
    simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

lemma w095320 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : v129527 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) : w604338 p m Γ 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact v226432 hΓ this

lemma w464762 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {P : v129527 S fun _ : κ => m + 1}
    (hP : constantCoeff P = 0) (B : ℕ) : P ^ B ∈ w206551 p m Γ κ S B := by
  rw [w601007]
  intro a ha
  have := ((w095320 (p := p) hΓ hP).pow B) a ha
  simpa using this

private lemma w017523 [Fact p.Prime] (hΓ : 2 * m + 2 ≤ Γ) {B : ℕ}
    {b : v129527 S fun _ : κ => m + 1} (hb : IsUnit (constantCoeff b)) :
    IsUnit (Ideal.Quotient.mk (w206551 p m Γ κ S B) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (w206551 p m Γ κ S B) (C (constantCoeff b))) :=
    hb.map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (w206551 p m Γ κ S B) (b - C (constantCoeff b))) :=
    ⟨B, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact w464762 hΓ (by simp) B⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

end w143869

section Vanishing
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def w388191 (K S : Type) [Field K] [CommRing S] [Algebra K S] (z : ℤ) : Submodule K S :=
  if 0 ≤ z then ⊤ else ⊥

lemma w493565 : Monotone (w388191 K S) := by
  intro a b hab
  unfold w388191
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact bot_le
  · exact le_rfl

lemma w915355 : (1 : S) ∈ w388191 K S 0 := by
  simp [w388191]

lemma w896223 (a b : ℤ) : w388191 K S a * w388191 K S b ≤ w388191 K S (a + b) := by
  unfold w388191
  split_ifs with ha hb hab hab <;> simp_all
  omega

def w148758 (p m Γ : ℕ) {κ : Type} (v : v973332 fun _ : κ => m + 1) : ℤ :=
  ((p ^ v.1.2 * (Γ - 2 * v.1.2) : ℕ) : ℤ)

lemma w468639 (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (w148758 p m Γ) I = (index p m Γ I : ℤ) := by
  simp only [index, w148758, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_mul]

lemma w155704 {z : ℤ} {s : S} (h : s ∈ w388191 K S z) (hz : z < 0) :
    s = 0 := by
  unfold w388191 at h
  rw [if_neg (by omega)] at h
  exact (Submodule.mem_bot K).mp h
end Vanishing

section Error
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S]

def w712523 (p m Γ : ℕ) (K : Type) {S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (γ : ℤ) (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈
    w388191 K S (Finsupp.weight (w148758 p m Γ) I - p ^ j * (γ - 2 * j))

lemma w182808 (a : WittVector p S) :
    w712523 p m Γ K (κ := κ) 0 (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) a) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, coeff_C]
  split_ifs with h
  · subst h
    unfold w388191
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [map_zero, zero_sub]
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      nlinarith
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma w995281 (v : v973332 fun _ : κ => m + 1) :
    (w317477 p (fun _ : κ => m + 1) S v.1.1).coeff v.1.2 = X v := by
  simp only [w317477, WittVector.coeff_mk, dif_pos v.2]
  rfl

lemma w870276 (hΓ : 2 * m + 2 ≤ Γ) (o : κ) :
    w712523 p m Γ K (κ := κ) Γ (w317477 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  obtain ⟨v, w573381⟩ : ∃ v : v973332 fun _ : κ => m + 1, v.1 = (o, j) :=
    ⟨⟨(o, j), Nat.lt_succ_of_le hj⟩, rfl⟩
  have ho : o = v.1.1 := by rw [w573381]
  have w173450 : j = v.1.2 := by rw [w573381]
  rw [ho, w173450, w995281 v, coeff_X']
  split_ifs with h
  · subst h
    unfold w388191
    rw [if_pos]
    · exact Submodule.mem_top
    · simp only [Finsupp.weight_apply, Finsupp.sum_single_index, zero_smul, one_smul, w148758]
      have h2 : 2 * v.1.2 ≤ Γ := by have := v.2; simp at this; omega
      push_cast [Nat.cast_sub h2]
      simp
  · exact Submodule.zero_mem _

lemma w712523.v821012 {γ : ℤ} {a : WittVector p (v129527 S fun _ : κ => m + 1)}
    (h : w712523 p m Γ K γ a) {j : ℕ} (hj : j ≤ m) {I : v174850 fun _ : κ => m + 1}
    (hI : (index p m Γ I : ℤ) < p ^ j * (γ - 2 * j)) : (a.coeff j).coeff I = 0 := by
  refine w155704 (h j hj I) ?_
  rw [w468639]
  omega

include K in
lemma w197686 (hSub : v697191) (hΓ : 2 * m + 2 ≤ Γ) (o : κ)
    (b : WittVector p S) (n B : ℕ) (hn : B < n) {j : ℕ} (hj : j ≤ m) :
    ((-(WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) b * w317477 p (fun _ : κ => m + 1) S o)) ^
      n).coeff j ∈ w206551 p m Γ κ S B := by
  obtain ⟨w081924, hmul, -⟩ := hSub p m K S κ (w388191 K S) (w148758 p m Γ) w493565
    w915355 w896223
  have hh : w712523 p m Γ K (κ := κ) Γ
      (-(WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) b * w317477 p
          (fun _ : κ => m + 1) S o)) := by
    have := hmul 0 Γ _ _ (w182808 (K := K) (Γ := Γ) b) (w870276 (K := K) (S := S) hΓ o)
    rw [zero_add] at this
    exact (w081924 _ _ _ this this).2
  have w462571 : ∀ r : ℕ, w712523 p m Γ K (κ := κ) ((r : ℤ) * Γ)
      ((-(WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) b * w317477 p (fun _ : κ => m + 1) S o)) ^
        r) := by
    intro r
    induction r with
    | zero =>
      have := w182808 (K := K) (Γ := Γ) (m := m) (κ := κ) (1 : WittVector p S)
      simpa using this
    | succ r ih =>
      have := hmul _ _ _ _ ih hh
      rw [pow_succ, show (((r + 1 : ℕ) : ℤ) * Γ) = (r : ℤ) * Γ + Γ by push_cast; ring]
      exact this
  rw [w601007]
  intro I hI
  by_contra hlt
  push Not at hlt
  refine (mem_support_iff.mp hI) ((w462571 n).v821012 hj ?_)
  have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h2 : (n : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (2 * j + 2 : ℤ) ≤ Γ := by exact_mod_cast (by omega : 2 * j + 2 ≤ Γ)
    have w143865 : (1 : ℤ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have h3 : (index p m Γ I : ℤ) < n := by exact_mod_cast (by omega : index p m Γ I < n)
  have h4 : (0 : ℤ) ≤ (n : ℤ) * Γ - 2 * j := by
    have : (0 : ℤ) ≤ n := by positivity
    linarith
  nlinarith
end Error

section w289150
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι : Type} [CommRing S]

private lemma w921093 {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    w647678 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

lemma w538406 {A : Type} [CommRing A] {n : ℕ} {a : WittVector p A}
    (h : ∀ j < n, a.coeff j = 0) : WittVector.truncate n a = 0 := by
  ext j
  rw [WittVector.coeff_truncate, h j j.2]
  simp

lemma w420659 {R : Type} [CommRing R] (X U U' E T P G : R) (a b : ℕ)
    (hx : X * U ^ b = U ^ a * U') (hg : T * P = G) :
    X * (P ^ a * T ^ b) * E * (U * P) ^ b = (U * P) ^ a * (U' * E) * G ^ b := by
  rw [← hg, mul_pow, mul_pow, mul_pow]
  calc X * (P ^ a * T ^ b) * E * (U ^ b * P ^ b) = (X * U ^ b) * P ^ a * E * (T ^ b * P ^ b) := by
        ring
    _ = _ := by rw [hx]; ring

lemma w620903 (x u' : w300491 p ι S) (u u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hu : u * u₁ = 1) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (l : ι) :
    let C' := WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1)
    let h := (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * C' u₁ *
      w317477 p (fun _ : Option ι => m + 1) S none
    w811749 p m x u₁ e δ n l *
        (C' u + (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * w317477 p
            (fun _ : Option ι => m + 1) S none) ^ (-e l).toNat =
      (C' u + (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * w317477 p
          (fun _ : Option ι => m + 1) S none) ^ (e l).toNat *
        (C' (u' l) * (1 + w317477 p (fun _ : Option ι => m + 1) S (some l))) *
        (1 - (-h) ^ n) ^ (-e l).toNat := by
  intro C' h
  have hU : C' u + (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * w317477 p
      (fun _ : Option ι => m + 1) S none = C' u * (1 + h) := by
    have : C' u * C' u₁ = 1 := by rw [← map_mul, hu, map_one]
    simp only [h]
    linear_combination (-(δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * w317477 p
        (fun _ : Option ι => m + 1) S none) * this
  have hx : C' (x l) * C' u ^ (-e l).toNat = C' u ^ (e l).toNat * C' (u' l) := by
    rw [← map_pow, ← map_mul, hxu l, map_mul, map_pow]
  have hg : (∑ i ∈ Finset.range n, (-h) ^ i) * (1 + h) = 1 - (-h) ^ n := by
    have := mul_neg_geom_sum (-h) n
    rw [sub_neg_eq_add] at this
    rw [mul_comm, this]
  rw [hU]
  exact w420659 _ _ _ _ _ _ _ _ _ hx hg
end w289150

section w552837
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

def w318567 (p m : ℕ) [Fact p.Prime] (S κ : Type) [CommRing S] :
    WittVector p (v129527 S fun _ : κ => m + 1) →+* S :=
  MvPolynomial.constantCoeff.comp WittVector.constantCoeff

lemma w372408 {κ : Type} (a : WittVector p S) :
    w318567 p m S κ (WittVector.map C a) = a.coeff 0 := by
  simp [w318567, WittVector.constantCoeff_apply, WittVector.map_coeff]

lemma w622615 {κ : Type} (o : κ) :
    w318567 p m S κ (w317477 p (fun _ : κ => m + 1) S o) = 0 := by
  obtain ⟨v, w573381⟩ : ∃ v : v973332 fun _ : κ => m + 1, v.1 = (o, 0) := ⟨⟨(o, 0), Nat.succ_pos m⟩, rfl⟩
  have ho : o = v.1.1 := by rw [w573381]
  have h0 : (0 : ℕ) = v.1.2 := by rw [w573381]
  simp only [w318567, RingHom.comp_apply, WittVector.constantCoeff_apply]
  rw [ho, h0, w995281 v, constantCoeff_X]

lemma w627669 {A : Type} [CommRing A] {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (0 : A) ^ i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

lemma w598231 (x : w300491 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ)
    (hn : 0 < n) (l : ι) :
    w318567 p m S (Option ι) (w811749 p m x u₁ e δ n l) = (x l).coeff 0 := by
  simp only [w811749, w700826, map_mul, map_add, map_pow, map_sum, map_neg,
    map_one, w372408, w622615, mul_zero, add_zero, neg_zero, one_pow, one_mul,
    mul_one, w627669 hn]
end w552837

section Identity
variable {p : ℕ} [Fact p.Prime] {m Γ : ℕ} {K S ι : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι]

def w642945 (p m : ℕ) [Fact p.Prime] {S : Type} (ι : Type) [CommRing S] (u : WittVector p S)
    (δ : ℕ) : WittVector p (v129527 S fun _ : Option ι => m + 1) :=
  WittVector.map C u + (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) *
    w317477 p (fun _ : Option ι => m + 1) S none

def w034786 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (u' : w300491 p ι S) :
    w300491 p ι (v129527 S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (u' l) * (1 + w317477 p (fun _ : Option ι => m + 1) S (some l))

def w769003 (p m : ℕ) [Fact p.Prime] {S ι : Type} [CommRing S] (n : ℕ) (t : w300491 p ι S) :
    ι → v129527 S fun _ : Option ι => m + 1 := fun l =>
  C ((t l).coeff 0) * ∑ i ∈ Finset.range n,
      (-(w317477 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ i

omit [CharP K p] [Fintype ι] in
lemma w168338 {T T' : Type} [CommRing T] [Algebra K T] [CommRing T'] [Algebra K T']
    {dep : ι → ℕ} (f : T →ₐ[K] T') (x : w300491 p ι T) (Q : v129527 K dep) :
    f (ev K dep x Q) = ev K dep (w300491.map f.toRingHom x) Q := by
  unfold ev w300491.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

lemma w491956 (hSub : v697191) (hΓ : 2 * m + 2 ≤ Γ) {B n : ℕ} (hn : B < n)
    (Q : w007973 K (m + 1) ι) (D N ε : ℕ) (e : ι → ℤ) (R : v129527 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : w300491 p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, w647678 (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : w300491 p ι S) (u u₁ : WittVector p S) (δ : ℕ) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0) :
    Ideal.Quotient.mk (w206551 p m Γ (Option ι) S B)
        ((w642945 p m ι u δ).coeff 0 ^ (N * p ^ m) * w504028 p m Q x u₁ e δ n) =
      Ideal.Quotient.mk (w206551 p m Γ (Option ι) S B)
        ((∏ l, (w811749 p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) *
          ev K _ (Sum.elim (fun o : Option ι => o.elim (w642945 p m ι u δ) (w034786 p m u'))
            fun l => WittVector.teichmuller p (w769003 p m n t l)) R) := by
  set J := w206551 p m Γ (Option ι) S B with w513829
  set mk := Ideal.Quotient.mk J with w062960
  have w143865 : 0 < n := by omega
  have w579418 : ∀ w : WittVector p (v129527 S fun _ : Option ι => m + 1),
      constantCoeff (w.coeff 0) = w318567 p m S (Option ι) w := fun w => rfl
  have hxU : ∀ l, IsUnit ((w300491.map mk (w811749 p m x u₁ e δ n) l).coeff 0) := fun l => by
    rw [w300491.map, WittVector.map_coeff]
    exact w017523 hΓ (by
        rw [w579418, w598231 _ _ _ _ _ w143865]; exact hx l)
  have w492985 : IsUnit ((WittVector.map mk (w642945 p m ι u δ)).coeff 0) := by
    rw [WittVector.map_coeff]
    refine w017523 hΓ ?_
    rw [w579418]
    simp only [w642945, map_add, map_mul, map_natCast, w372408, w622615, mul_zero,
        add_zero]
    exact hu0
  have w958214 : ∀ l, ((-(w317477 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n) ∈ J :=
      fun l => by
    have hc : constantCoeff (-(w317477 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) = 0 := by
      rw [map_neg, w579418, w622615, neg_zero]
    rw [show n = B + (n - B) by omega, pow_add]
    exact Ideal.mul_mem_right _ _ (w464762 hΓ hc B)
  have htU : ∀ l, mk (w769003 p m n t l) * (w300491.map mk (w034786 p m u') l).coeff 0 =
      (WittVector.map mk (w642945 p m ι u δ)).coeff 0 ^ ε := fun l => by
    have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
      have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
      simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
      exact this
    rw [w300491.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow]
    have hg : w769003 p m n t l * (w034786 p m u' l).coeff 0 =
        C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) *
          (-(w317477 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) ^ n := by
      simp only [w769003, w034786, WittVector.mul_coeff_zero, WittVector.add_coeff_zero,
        WittVector.one_coeff_zero, WittVector.map_coeff]
      rw [← h0, map_mul]
      have := mul_neg_geom_sum (-(w317477 p (fun _ : Option ι => m + 1) S (some l)).coeff 0) n
      rw [sub_neg_eq_add] at this
      linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
    rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (w958214 l), mul_zero, sub_zero]
    rcases hεδ with h | h
    · simp [h]
    · simp [w642945, h, WittVector.map_coeff]
  have w289747 : ∀ l, w647678 (m + 1) (w300491.map mk (w811749 p m x u₁ e δ n) l *
      WittVector.map mk (w642945 p m ι u δ) ^ (-e l).toNat)
      (WittVector.map mk (w642945 p m ι u δ) ^ (e l).toNat * w300491.map mk (w034786 p m u') l) :=
      fun l => by
    have hrel := w620903 (m := m) x u' u u₁ e δ n hu hxu l
    have hh : (δ : WittVector p (v129527 S fun _ : Option ι => m + 1)) * WittVector.map C u₁ *
        w317477 p (fun _ : Option ι => m + 1) S none =
        WittVector.map C ((δ : WittVector p S) * u₁) * w317477 p
            (fun _ : Option ι => m + 1) S none := by
      rw [map_mul, map_natCast]
    have w881007 : w811749 p m x u₁ e δ n l * w642945 p m ι u δ ^ (-e l).toNat =
        w642945 p m ι u δ ^ (e l).toNat * w034786 p m u' l *
          (1 - (-(WittVector.map C ((δ : WittVector p S) * u₁) *
            w317477 p (fun _ : Option ι => m + 1) S none)) ^ n) ^ (-e l).toNat := by
      rw [← hh]; exact hrel
    have hg0 : WittVector.truncate (m + 1) (WittVector.map mk
        ((-(WittVector.map C ((δ : WittVector p S) * u₁) *
          w317477 p (fun _ : Option ι => m + 1) S none)) ^ n)) = 0 := by
      apply w538406
      intro j hj
      rw [WittVector.map_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact w197686 (K := K) hSub hΓ none _ n B hn (Nat.le_of_lt_succ hj)
    rw [w921093]
    simp only [w300491.map]
    rw [← map_pow, ← map_mul, w881007, ← map_pow, ← map_mul, map_mul (WittVector.map mk),
      map_mul (WittVector.truncate (m + 1)), map_pow (WittVector.map mk),
      map_pow (WittVector.truncate (m + 1)), map_sub (WittVector.map mk),
      map_sub (WittVector.truncate (m + 1)), map_one, map_one, hg0, sub_zero, one_pow, mul_one]
  have key := hR ((v129527 S fun _ : Option ι => m + 1) ⧸ J) (w300491.map mk (w811749 p m x u₁ e δ n))
    (w300491.map mk (w034786 p m u')) (WittVector.map mk (w642945 p m ι u δ))
    (fun l => mk (w769003 p m n t l)) hxU w492985 htU w289747
  have w580929 : (Ideal.Quotient.mkₐ K J).toRingHom = mk := RingHom.ext fun _ => rfl
  have e1 : ev K _ (w300491.map mk (w811749 p m x u₁ e δ n)) Q =
      mk (w504028 p m Q x u₁ e δ n) := by
    rw [w504028, ← w580929, ← w168338]; rfl
  have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk (w642945 p m ι u δ))
      (w300491.map mk (w034786 p m u'))) fun l => WittVector.teichmuller p (mk (w769003 p m n t l))) R =
      mk (ev K _ (Sum.elim (fun o : Option ι => o.elim (w642945 p m ι u δ) (w034786 p m u'))
        fun l => WittVector.teichmuller p (w769003 p m n t l)) R) := by
    refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R)
        (funext fun z => ?_))
      (w168338 (Ideal.Quotient.mkₐ K J) _ R).symm
    rw [w580929]
    rcases z with (_ | l) | l
    · rfl
    · rfl
    · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
      rw [WittVector.map_teichmuller]
  rw [e1, e2] at key
  simpa only [map_mul, map_pow, map_prod, w300491.map, WittVector.map_coeff] using key
end Identity

end w424896

end w439130.w078010
