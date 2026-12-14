import P.M02833

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

variable {L P : Type} [Field L] [CharZero L] [CommRing P] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

abbrev w580876 (T : Fin (n + 1) → L) : Fin n → L := fun i => T i.succ
def w482091 {σ : Type} (T : σ → L) : MvPolynomial σ ℚ →+* L :=
  (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
@[simp] theorem w311250 {σ : Type} (T : σ → L) (f : MvPolynomial σ ℚ) : w482091 T f = MvPolynomial.aeval T f := rfl
theorem w013606 {σ S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (hq : ∀ q : ℚ, (q : L) ∈ A) (f : MvPolynomial σ ℚ) : w482091 x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hq a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using hx i)
theorem w095943 {σ : Type} {y y' : σ → L} (h : AlgebraicIndependent ℚ y') (h1 : ∀ i, y' i = y i ∨ y' i = (y i)⁻¹) :
    w046834 (v436134 y) (w482091 y') := by
  refine w887750 (algebraicIndependent_iff_injective_aeval.1 h) (w013606 _ (fun i => ?_) (SubfieldClass.ratCast_mem _))
    fun i => ?_
  · rcases h1 i with e | e <;> rw [e]
    exacts [w176578 y i, inv_mem (w176578 y i)]
  · have : y' i ∈ Subfield.closure (Set.range (w482091 y')) := Subfield.subset_closure ⟨MvPolynomial.X i, by simp⟩
    rcases h1 i with e | e <;> rw [e] at this
    exacts [this, inv_mem_iff.1 this]
theorem w470339 {σ : Type} (m : ℕ) (h : m ≠ 0) : IsUnit (m : MvPolynomial σ ℚ) := by
  simpa using (Ne.isUnit (Nat.cast_ne_zero.2 h : (m : ℚ) ≠ 0)).map (MvPolynomial.C (σ := σ) (R := ℚ))

structure w924622 (T : Fin (n + 1) → L) (O : ValuationSubring L) : Prop where
  ne : T 0 ≠ 0
  lt : O.valuation (T 0) < 1
  one : ∀ c ∈ v436134 (w580876 T), c ≠ 0 → O.valuation c = 1

theorem w924622.v509008 (h : w924622 T O) {c : L} (hc : c ∈ v436134 (w580876 T)) : c ∈ O := by
  by_cases h0 : c = 0
  · rw [h0]; exact zero_mem O
  · exact (O.valuation_le_one_iff _).1 (h.one c hc h0).le
theorem w924622.eq (h : w924622 T O) {a c c' : L} (hc : c ∈ v436134 (w580876 T)) (hc' : c' ∈ v436134 (w580876 T)) (l : O.valuation (a - c) < 1)
    (l' : O.valuation (a - c') < 1) : c = c' := by
  by_contra hn
  have := O.valuation.map_sub_lt l' l
  rw [sub_sub_sub_cancel_left, h.one _ (sub_mem hc hc') (sub_ne_zero.2 hn)] at this
  exact lt_irrefl _ this
theorem w470813 (T : Fin (n + 1) → L) : v436134 (w580876 T) ≤ v436134 T :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)

def w450000 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
theorem w346756 : w450000 n (MvPolynomial.X 0) = 0 := by simp [w450000]
theorem w700786 (i : Fin n) : w450000 n (MvPolynomial.X i.succ) = MvPolynomial.X i := by simp [w450000]
theorem w124184 (J : MvPolynomial (Fin (n + 1)) ℤ) :
    MvPolynomial.X 0 ∣ J - MvPolynomial.rename Fin.succ (w450000 n J) := by
  induction J using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [w346756]
    · rw [map_mul, w700786, map_mul, MvPolynomial.rename_X, ← sub_mul]; exact hp.mul_right _
theorem w630042 (F : MvPolynomial (Fin n) ℤ) : w450000 n (MvPolynomial.rename Fin.succ F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.rename_X, w700786]
theorem w642267 {J : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ J) : w450000 n J ≠ 0 := fun e =>
  h (by simpa [e] using w124184 J)
theorem w721603 (F : MvPolynomial (Fin n) ℤ) : w059768 (w580876 T) F = w059768 T (MvPolynomial.rename Fin.succ F) := by
  rw [w576856, w576856, MvPolynomial.aeval_rename]; rfl
theorem w920400 (h : AlgebraicIndependent ℚ T) : AlgebraicIndependent ℚ (w580876 T) := h.comp _ (Fin.succ_injective n)

theorem Over.v116123 (h : AlgebraicIndependent ℚ T) (hO : Over (w059768 T) (MvPolynomial.X 0) O) : w924622 T O := by
  have u : ∀ F, F ≠ 0 → O.valuation (w059768 (w580876 T) F) = 1 := fun F hF => by
    rw [w721603]
    refine hO.v791575 fun d => hF ?_
    have := map_dvd (w450000 n) d
    rwa [w346756, w630042, zero_dvd_iff] at this
  refine ⟨h.ne_zero 0, (w065117 h hO).lt, fun c hc h0 => ?_⟩
  have hF := w042532 (w920400 h)
  obtain ⟨x, y, hy, e⟩ := hF.w348245 ⟨c, hc⟩
  have hx : x ≠ 0 := by rintro rfl; exact mul_ne_zero h0 (hF.v164908 hy) (e.trans (map_zero _))
  have := congrArg O.valuation e
  rwa [map_mul, u x hx, u y hy, mul_one] at this
theorem Over.w620971 (hO : Over (w059768 T) (MvPolynomial.X 0) O) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    O.valuation (w059768 T J - w059768 (w580876 T) (w450000 n J)) < 1 := by
  rw [w721603, ← map_sub]; exact (hO _).2.2 (w124184 J)

abbrev w512553 (j : P →+* L) (s : L) : P[X] →+* L := eval₂RingHom j s
variable {j : P →+* L} {s : L}
theorem w031023 : w512553 j s X = s := eval₂_X _ _
theorem w458436 (x : P) : w512553 j s (C x) = j x := eval₂_C _ _
theorem w715081 {S : Type} [SetLike S L] [SubringClass S L] (A : S) (h : ∀ x, j x ∈ A) (hs : s ∈ A) (x : P[X]) :
    w512553 j s x ∈ A := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a => rw [coe_eval₂RingHom, eval₂_monomial]; exact mul_mem (h a) (pow_mem hs m)
theorem w046834.k (hκ : w046834 (v436134 (w580876 T)) j) (x : P) : j x ∈ v436134 (w580876 T) := by
  obtain ⟨b, hb⟩ := hκ.mem x; rw [hb]; exact b.2

theorem w924622.over (h : w924622 T O) (hκ : w046834 (v436134 (w580876 T)) j) (hs : O.valuation s < 1) : Over (w512553 j s) X O := by
  have m := w715081 O (fun x => h.v509008 (hκ.k x)) ((O.valuation_le_one_iff _).1 hs.le)
  have l : ∀ x, O.valuation (w512553 j s (X * x)) < 1 := fun x => by
    rw [map_mul, map_mul, w031023]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (m x))) hs
  refine fun x => ⟨m x, fun hx => ?_, by rintro ⟨y, rfl⟩; exact l y⟩
  obtain ⟨y, hy⟩ := X_dvd_sub_C (p := x)
  have := l y
  rw [← hy, map_sub, w458436] at this
  exact X_dvd_iff.2 (hκ.inj ((h.eq (hκ.k _) (zero_mem _) this (by rwa [sub_zero])).trans (map_zero j).symm))

variable [IsDomain P] [UniqueFactorizationMonoid P]

theorem w924622.w348245 (h : w924622 T O) (hκ : w046834 (v436134 (w580876 T)) j) (hs : O.valuation s < 1) (hK : s ∈ v436134 T) {c : P}
    (hc : T 0 = j c * s) : w046834 (v436134 T) (w512553 j s) := by
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hc, mul_zero])
  have m : ∀ x, w512553 j s x ∈ Subfield.closure (Set.range (w512553 j s)) := fun x => Subfield.subset_closure ⟨x, rfl⟩
  refine w887750 ((injective_iff_map_eq_zero _).2 fun x hx => ?_) (w715081 _ (fun x => w470813 T (hκ.k x)) hK)
    (Fin.cases ?_ fun i => ?_)
  · by_contra h0
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor h0 prime_X.irreducible
    rw [map_mul, map_pow, w031023] at hx
    have := (h.over hκ hs).v791575 ha
    rw [(mul_eq_zero.1 hx).resolve_left (pow_ne_zero k s0), map_zero] at this
    exact zero_ne_one this
  · have := m (C c * X)
    rwa [map_mul, w458436, w031023, ← hc] at this
  · obtain ⟨x, y, hy, e⟩ := hκ.w348245 ⟨_, w176578 (w580876 T) i⟩
    have := div_mem (m (C x)) (m (C y))
    rwa [w458436, w458436, ← e, mul_div_cancel_right₀ _ (hκ.v164908 hy)] at this

theorem w924622.w850033 (h : w924622 T O) (hκ : w046834 (v436134 (w580876 T)) j) (b : v436134 T) (hb : (b : L) ∈ O) :
    ∃ c ∈ v436134 (w580876 T), O.valuation (b - c) < 1 := by
  have hO := h.over hκ h.lt
  obtain ⟨x, y, -, e, hr⟩ := (h.w348245 hκ h.lt (w176578 T 0) (c := 1) (by simp)).v040221 b
  have w253539 : j (y.coeff 0) ≠ 0 := hκ.v164908 fun e => hr X O prime_X hO hb (X_dvd_iff.2 e)
  have hx := (hO _).2.2 (X_dvd_sub_C (p := x))
  have hy := (hO _).2.2 (X_dvd_sub_C (p := y))
  rw [map_sub, w458436] at hx hy
  refine ⟨_, div_mem (hκ.k (x.coeff 0)) (hκ.k (y.coeff 0)), ?_⟩
  have e' : (b : L) - j (x.coeff 0) / j (y.coeff 0) =
      (w512553 j (T 0) x - j (x.coeff 0) - b * (w512553 j (T 0) y - j (y.coeff 0))) / j (y.coeff 0) := by
    rw [← e]; change _ = ((b : L) * _ - _ - _) / _; field_simp; ring
  rw [e', map_div₀, h.one _ (hκ.k _) w253539, div_one]
  refine O.valuation.map_sub_lt hx ?_
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hb)) hy

theorem w021514 (a : O) : IsLocalRing.residue O a = 0 ↔ O.valuation a < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a)

theorem w924622.w341322 (h : w924622 T O) (hκ : w046834 (v436134 (w580876 T)) j) (hs : O.valuation s < 1) {b c : L}
    (hb : (w512553 j s).IsIntegralElem b) (hc : c ∈ v436134 (w580876 T)) (l : O.valuation (b - c) < 1) : ∃ r, j r = c := by
  have hO := h.over hκ hs
  have w635820 : b ∈ O := (w912447 _).1 hb O fun x => (hO x).1
  let ρ := IsLocalRing.residue O
  let j' : P[X] →+* O := (w512553 j s).codRestrict O fun x => (hO x).1
  let ι : v436134 (w580876 T) →+* O := (algebraMap (v436134 (w580876 T)) L).codRestrict O fun x => h.v509008 x.2
  let w648164 : P →+* v436134 (w580876 T) := j.codRestrict _ hκ.k
  have e : ρ.comp j' = (ρ.comp ι).comp (w648164.comp constantCoeff) := RingHom.ext fun x => by
    change ρ (j' x) = ρ (ι (w648164 (x.coeff 0)))
    rw [← sub_eq_zero, ← map_sub, w021514]
    have := (hO _).2.2 (X_dvd_sub_C (p := x))
    rwa [map_sub, w458436] at this
  obtain ⟨Q, hQ, h0⟩ := hb
  have h1 : Q.eval₂ j' ⟨b, w635820⟩ = 0 := Subtype.ext ((hom_eval₂ Q j' O.subtype _).trans h0)
  have h2 : ρ ⟨b, w635820⟩ = (ρ.comp ι) ⟨c, hc⟩ := by
    change _ = ρ (ι _); rw [← sub_eq_zero, ← map_sub, w021514]; exact l
  have h3 := hom_eval₂ Q j' ρ ⟨b, w635820⟩
  rw [h1, map_zero, e, h2, ← hom_eval₂] at h3
  have h4 := (map_eq_zero _).1 h3.symm
  refine hκ.w298752 (b := ⟨c, hc⟩) ⟨Q.map constantCoeff, hQ.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ Q (w648164.comp constantCoeff) (algebraMap (v436134 (w580876 T)) L) _).symm.trans (by rw [h4, map_zero])

theorem w924622.w609506 (ext : w745613) (h : w924622 T O) (hT : AlgebraicIndependent ℚ T) {a : L} {D : ℕ} {B : ℝ} (ha : w357067 T a D B)
    {F : MvPolynomial (Fin n) ℤ} (l : O.valuation (a - w059768 (w580876 T) F) < 1) : w418758 F D B := by
  intro t r h1 h2
  have hκ := w095943 (y := w580876 T) (w920400 hT) fun _ => .inl rfl
  have hO := h.over hκ h.lt
  have hi : ∀ b ∈ w377109 T, (w512553 (w482091 (w580876 T)) (T 0)).IsIntegralElem b := fun b hb => (w912447 _).2 fun V hV =>
    w160371.1 hb V (Fin.cases (by simpa using hV X) fun i => by simpa using hV (C (MvPolynomial.X i)))
      fun q => by simpa using hV (C (MvPolynomial.C q))
  let ρ : w377109 T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp
    ((w377109 T).subtype.codRestrict O fun b => (w912447 _).1 (hi b b.2) O fun x => (hO x).1)
  have hρ : ∀ b : w377109 T, ρ.rangeRestrict b = 0 ↔ O.valuation (b : L) < 1 := fun b =>
    Subtype.ext_iff.trans (w021514 _)
  let w542547 : (MvPolynomial (Fin n) ℚ)[X] →+* w377109 T := (w512553 (w482091 (w580876 T)) (T 0)).codRestrict _
    (w715081 _ (w013606 _ (fun i => w113124 T _) (w058158 T)) (w113124 T 0))
  obtain ⟨ψ, hψ⟩ := ext _ _ ℂ (ρ.rangeRestrict.comp w542547) ((w482091 t).comp constantCoeff)
    (RingHom.IsIntegral.trans _ _ (fun b => by
      obtain ⟨Q, hQ, h0⟩ := hi b b.2
      exact ⟨Q, hQ, Subtype.ext ((hom_eval₂ Q w542547 (w377109 T).subtype _).trans h0)⟩)
      (RingHom.isIntegral_of_surjective _ ρ.rangeRestrict_surjective)) fun x hx => by
        have := X_dvd_iff.1 ((hO x).2.1 ((hρ (w542547 x)).1 hx))
        change w482091 t (x.coeff 0) = 0
        rw [this, map_zero]
  have v1 : ∀ x, val (ψ.comp ρ.rangeRestrict) (w512553 (w482091 (w580876 T)) (T 0) x) = w482091 t (x.coeff 0) := fun x =>
    (v013988 _ (w542547 x)).trans (RingHom.congr_fun hψ x)
  have v2 : ∀ i, val (ψ.comp ρ.rangeRestrict) (w580876 T i) = t i := fun i => by simpa using v1 (C (MvPolynomial.X i))
  have v3 : val (ψ.comp ρ.rangeRestrict) (T 0) = 0 := by simpa using v1 X
  have := ha.2 (ψ.comp ρ.rangeRestrict) r h1 (Fin.cases (by rw [v3, norm_zero]; linarith) fun i => (v2 i).symm ▸ h2 i)
  have m : w059768 (w580876 T) F ∈ w377109 T := w713358 _ (fun i => w113124 T _) F
  have e := v701206 (ψ.comp ρ.rangeRestrict) ha.w564880 m
  rw [w273828 _ (sub_mem ha.w564880 m), RingHom.comp_apply, (hρ _).2 l, map_zero, eq_comm, sub_eq_zero, w576856,
    w921950 _ fun i => w113124 T _] at e
  simp only [v2] at e
  rwa [e] at this

variable (δ : Derivation ℤ L L)

theorem w150280 (q : ℚ) : δ q = 0 := by
  rw [Rat.cast_def, δ.leibniz_div, δ.map_intCast, δ.map_natCast]; simp
theorem w066852 (h : ∀ i, i ≠ 0 → δ (T i) = 0) {c : L} (hc : c ∈ v436134 (w580876 T)) : δ c = 0 := by
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _ i.succ_ne_zero
  | algebraMap x => exact w150280 δ x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [δ.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [δ.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
theorem w173998 (h : ∀ x, δ (j x) = 0) (hs : δ s = s) (x : P[X]) : δ (w512553 j s x) = w512553 j s (X * derivative x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial m a =>
    rw [derivative_monomial, map_mul, w031023, coe_eval₂RingHom, eval₂_monomial, eval₂_monomial, δ.leibniz, h,
      δ.leibniz_pow, hs, map_mul, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul]; ring

variable [IsAlgClosed L] [Algebra.IsAlgebraic (v436134 T) L]

theorem w570603 {V : ValuationSubring L} (g : L ≃ₐ[v436134 T] L) {a : L} (ha : a ∈ v436134 T) (h : a ∈ V) :
    a ∈ V.comap (g : L →+* L) := ValuationSubring.mem_comap.2 (by
  have : g a = a := g.commutes ⟨a, ha⟩
  rwa [RingHom.coe_coe, this])

theorem w924622.v798554 (h : w924622 T O) (hκ : w046834 (v436134 (w580876 T)) j) (hQ : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P))
    (d0 : δ (T 0) = T 0) (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {w w₀ f c : L} (hw : w ∈ v436134 T) (hw₀ : w₀ ∈ v436134 (w580876 T))
    (w579066 : w₀ ≠ 0) (hww : O.valuation (w - w₀) < 1)
    (hwI : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → w ∈ V)
    (hf : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → f ∈ V) (Λ : Finset (ℕ × ℕ)) (k : ℕ)
    (hD : ∀ V : ValuationSubring L, (∀ x, j x ∈ V) → T 0 ∈ V → (T 0 * w)⁻¹ ∈ V → w026565 δ Λ f ∈ V)
    (hO : ∀ g : L ≃ₐ[v436134 T] L, O.valuation (g (w026565 δ Λ f)) ≤ O.valuation (T 0) ^ k)
    {ι : Type} (B : Finset ι) (g : ι → L ≃ₐ[v436134 T] L) (hc : c ∈ v436134 (w580876 T))
    (l : O.valuation (∑ i ∈ B, g i (w026565 δ Λ f) / T 0 ^ k - c) < 1) : ∃ r, j r = w₀ ^ k * c := by
  obtain ⟨J, w513829⟩ := (h.w348245 hκ h.lt (w176578 T 0) (c := 1) (by simp)).w298752 (b := ⟨w, hw⟩)
    ((w912447 _).2 fun V hV => hwI V (fun x => by simpa using hV (C x)) (by simpa using hV X))
  change _ = w at w513829
  have e0 : j (J.coeff 0) = w₀ := h.eq (hκ.k _) hw₀ (by
    have := ((h.over hκ h.lt) _).2.2 (X_dvd_sub_C (p := J))
    rwa [map_sub, w458436, w513829] at this) hww
  set c₀ := J.coeff 0
  have u0 := h.one _ hw₀ w579066
  obtain ⟨s, hs⟩ : ∃ s, T 0 = w₀ * s := ⟨T 0 / w₀, by field_simp⟩
  have s0 : s ≠ 0 := by rintro rfl; exact h.ne (by rw [hs, mul_zero])
  have w821985 : s ∈ v436134 T := by
    have := div_mem (w176578 T 0) (w470813 T hw₀)
    rwa [hs, mul_div_cancel_left₀ _ w579066] at this
  have w356495 : O.valuation s = O.valuation (T 0) := by rw [hs, map_mul, u0, one_mul]
  have w398810 : δ s = s := by
    rw [hs, δ.leibniz, w066852 δ d1 hw₀, smul_zero, add_zero, smul_eq_mul] at d0
    exact mul_left_cancel₀ w579066 d0
  have w222901 := w356495.trans_lt h.lt
  have hF := h.w348245 hκ w222901 w821985 (c := c₀) (by rw [e0, hs])
  have hX := h.over hκ w222901
  have w732350 := w173998 δ (fun x => w066852 δ d1 (hκ.k x)) w398810
  have hK := hF.w107538 δ fun x => ⟨_, w732350 x⟩
  have w617143 : w512553 j s (C c₀ * X) = T 0 := by rw [map_mul, w458436, w031023, e0, hs]
  set w632181 : P[X] := 1 + X * J.divX.comp (C c₀ * X) with hJt
  have w784294 : w = w₀ * w512553 j s w632181 := by
    have : w512553 j s (J.divX.comp (C c₀ * X)) = w512553 j (T 0) J.divX := by rw [← w617143]; exact eval₂_comp _
    rw [hJt, map_add, map_mul, this, map_one, w031023, ← w513829]
    conv_lhs => rw [← divX_mul_X_add J, map_add, map_mul, w031023, w458436, e0]
    linear_combination w512553 j (T 0) J.divX * hs
  have hQ' : ∀ m : ℕ, m ≠ 0 → IsUnit (m : P[X]) := fun m hm => by simpa using (hQ m hm).map (C (R := P))
  have w688084 : w632181 ≠ 0 := fun e => by simpa [hJt] using congrArg (coeff · 0) e
  have w848893 : ∀ g : L ≃ₐ[v436134 T] L, g (w026565 δ Λ f) / s ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow, w356495]; exact div_le_one_of_le₀ (hO g) zero_le
  obtain ⟨m, hm⟩ := hF.clear hQ' (a := ∑ i ∈ B, g i (w026565 δ Λ f) / s ^ k) w688084 fun π hπ w903079 => by
    suffices ∃ V, Over (w512553 j s) π V ∧ ∀ g : L ≃ₐ[v436134 T] L, g (w026565 δ Λ f) / s ^ k ∈ V by
      obtain ⟨V, h1, h2⟩ := this
      refine ⟨V, h1, fun g' => ?_⟩
      have : g' s = s := g'.commutes ⟨s, w821985⟩
      simp only [map_sum, map_div₀, map_pow, this]
      exact sum_mem fun i _ => h2 (g' * g i)
    by_cases dX : π ∣ X
    · exact ⟨O, hX.v084743 prime_X hπ dX, w848893⟩
    obtain ⟨V, hV⟩ := w190813 _ L (w512553 j s) π hF.inj hπ
    refine ⟨V, hV, fun g => w616424 (w := s ^ k) (by
      have := hV.v791575 dX
      rw [w031023] at this; rw [map_pow, this, one_pow]) ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k s0)]
    have m1 : ∀ x, j x ∈ V.comap (g : L →+* L) := fun x => w570603 g (w470813 T (hκ.k x)) (by simpa using (hV (C x)).1)
    have w066881 : T 0 ∈ V.comap (g : L →+* L) := w570603 g (w176578 T 0) (w617143 ▸ (hV _).1)
    by_cases w849597 : π ∣ C c₀
    · obtain ⟨q, hq⟩ := hF.mem π
      have c0 : c₀ ≠ 0 := fun e => w579066 (by rw [← e0, e, map_zero])
      have hd : π.natDegree = 0 := by simpa using natDegree_le_of_dvd w849597 (C_ne_zero.2 c0)
      have ld := (hV.w739387 hF hπ (fun m hm d => hπ.not_isUnit (isUnit_of_dvd_unit d (hQ' m hm))) hq).v341924 δ
        (hV.v222264 hF hπ δ (fun x => w732350 x ▸ (hV _).1) (by rw [w732350, derivative_of_natDegree_zero hd]; simp))
      rw [← w862795 δ g (w778900 δ hK g), ← V.valuation_le_one_iff]
      exact (w582434 δ ld Λ _).trans ((V.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 (hf _ m1 w066881)))
    · refine ValuationSubring.mem_comap.1 (hD _ m1 w066881 (w570603 g (inv_mem (mul_mem (w176578 T 0) hw)) ?_))
      have u1 := hV.v791575 w849597
      have w780697 := hV.v791575 dX
      rw [w458436, e0] at u1; rw [w031023] at w780697
      rw [← V.valuation_le_one_iff, map_inv₀, w784294, hs, map_mul, map_mul, map_mul, u1, w780697, hV.v791575 w903079]; simp
  refine h.w341322 hκ w222901 hm (mul_mem (pow_mem hw₀ k) hc) ?_
  have w654381 : ∑ i ∈ B, g i (w026565 δ Λ f) / s ^ k ∈ O := sum_mem fun i _ => w848893 _
  have w986238 : ∑ i ∈ B, g i (w026565 δ Λ f) / s ^ k = w₀ ^ k * ∑ i ∈ B, g i (w026565 δ Λ f) / T 0 ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow]; field_simp
  have l1 := (hX _).2.2 ((show X ∣ w632181 - 1 from ⟨_, add_sub_cancel_left _ _⟩).trans (sub_one_dvd_pow_sub_one w632181 m))
  rw [map_sub, map_pow, map_one] at l1
  set a := ∑ i ∈ B, g i (w026565 δ Λ f) / s ^ k
  have e : w512553 j s w632181 ^ m * a - w₀ ^ k * c = (w512553 j s w632181 ^ m - 1) * a + w₀ ^ k * (∑ i ∈ B, g i (w026565 δ Λ f) / T 0 ^ k - c) := by
    linear_combination w986238
  rw [e]
  refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 w654381)) l1
  · rwa [map_pow, u0, one_pow, one_mul]

end w810138.w250134
