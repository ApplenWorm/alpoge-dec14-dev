import P.M45247
set_option autoImplicit false
noncomputable section
namespace w810138.w250134.w036596
open MvPolynomial

def w497977 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
namespace w497977
variable {f f' : ℕ → ℕ}
theorem const (a : ℕ) : w497977 fun _ => a :=
  ⟨a, fun _ hX => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hX a)⟩
theorem v011996 : w497977 fun X => X := ⟨1, fun X _ => by simp⟩
theorem mul (h : w497977 f) (h' : w497977 f') : w497977 fun X => f X * f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  exact ⟨c + c', fun X hX => by rw [pow_add]; exact Nat.mul_le_mul (h X hX) (h' X hX)⟩
theorem add (h : w497977 f) (h' : w497977 f') : w497977 fun X => f X + f' X := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun X hX => ?_⟩
  have a : f X ≤ X ^ (c + c') := (h X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have b : f' X ≤ X ^ (c + c') := (h' X hX).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := Nat.mul_le_mul_left (X ^ (c + c')) hX
  rw [pow_succ]
  show f X + f' X ≤ _
  omega
end w497977

abbrev v071449 {τ : Type} (f : MvPolynomial τ ℤ) (Y : ℕ) : Prop := w418758 f Y (2 ^ Y)
abbrev w134706 {σ L : Type} [Field L] (T : σ → L) (a : L) (Y : ℕ) : Prop := w357067 T a Y (2 ^ Y)
theorem v847862 {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
theorem w755410 (a : ℕ) : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
theorem w431789 {n a : ℕ} (h : n ≤ 2 ^ a) : (n : ℝ) ≤ 2 ^ a := by exact_mod_cast h

section
variable {τ : Type} {f f' : MvPolynomial τ ℤ} {Y Y' : ℕ}
theorem w172116 (h : v071449 f Y) (hY : Y ≤ Y') : v071449 f Y' := h.mono hY (v847862 hY)
theorem w234773 (h : v071449 f Y) (h' : v071449 f' Y') : v071449 (f * f') (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem w789778 (h : v071449 f Y) (h' : v071449 f' Y) : v071449 (f - f') (Y + 1) :=
  (h.v121055 h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem w587355 {n : ℕ} (h : n ≤ 2 ^ Y) : v071449 (C (n : ℤ) : MvPolynomial τ ℤ) Y :=
  (w418758.C (n : ℤ)).mono (Nat.zero_le Y) (by simpa using w431789 h)
theorem w913296 (i : τ) : v071449 (X i : MvPolynomial τ ℤ) 1 := (w418758.X i).mono le_rfl (by norm_num)
theorem w585800 (h : v071449 f Y) (n : ℕ) : v071449 (f ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem w702801 {τ' : Type} {x : τ → MvPolynomial τ' ℤ} (h : v071449 f Y) (hx : ∀ i, v071449 (x i) Y') :
    v071449 (aeval x f) (Y + Y' * Y) :=
  (h.comp (w755410 Y') hx).mono (Nat.le_add_left _ _) (by rw [← pow_mul, ← pow_add])
theorem w961414 {n : ℤ} (h : v071449 (C n : MvPolynomial τ ℤ) Y) : n.natAbs ≤ 2 ^ Y := by
  have := h 0 1 le_rfl (by simp)
  simp only [eq_intCast, map_intCast, Complex.norm_intCast, one_pow, mul_one] at this
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this
theorem w084998 {a b : ℕ} (ha : a ≤ 2 ^ Y) (hb : b ≤ 2 ^ Y) (i j : τ) :
    v071449 (C (a : ℤ) * X i - C (b : ℤ) * X j : MvPolynomial τ ℤ) (Y + 1 + 1) :=
  w789778 (w234773 (w587355 ha) (w913296 i)) (w234773 (w587355 hb) (w913296 j))
theorem w858339 {F : Type} [Field F] {t : τ → F} (h : Indep t Y') (hY : Y ≤ Y') : Indep t Y :=
  fun f hf => h f (w172116 hf hY)
end

section
variable {σ L : Type} [Field L] {T : σ → L} {a b : L} {Y Y' : ℕ}
theorem w663026 (h : w134706 T a Y) (hY : Y ≤ Y') : w134706 T a Y' := h.mono hY (v847862 hY)
theorem w713040 (h : w134706 T a Y) (h' : w134706 T b Y') : w134706 T (a * b) (Y + Y') := (h.mul h').mono le_rfl (pow_add _ _ _).ge
theorem w058717 (h : w134706 T a Y) (h' : w134706 T b Y) : w134706 T (a + b) (Y + 1) :=
  (h.add h').mono (Nat.le_succ Y) (by rw [pow_succ]; linarith)
theorem w411683 {n : ℕ} (h : n ≤ 2 ^ Y) : w134706 T (n : L) Y := (w357067.natCast n).mono (Nat.zero_le Y) (w431789 h)
theorem w316937 (h : w134706 T a Y) (n : ℕ) : w134706 T (a ^ n) (n * Y) := (h.pow n).mono le_rfl (by rw [← pow_mul, mul_comm])
theorem w120593 : w134706 T 0 Y := by simpa using w411683 (T := T) (Nat.zero_le (2 ^ Y))
theorem w864645 {τ S : Type} [SetLike S L] [SubringClass S L] (A : S) {w : τ → L} (hw : ∀ i, w i ∈ A)
    (q : Polynomial (MvPolynomial τ ℤ)) (k : ℕ) : (q.map (w059768 w)).coeff k ∈ A := by
  rw [Polynomial.coeff_map]; exact w713358 A hw _
theorem w573959 {τ : Type} (w : τ → L) (c : τ → ℕ) (t : L) (f : MvPolynomial τ ℤ) :
    ((aeval (fun i => Polynomial.C (X i) + Polynomial.C (C (c i : ℤ)) * Polynomial.X) f :
      Polynomial (MvPolynomial τ ℤ)).map (w059768 w)).eval t = aeval (fun i => w i + c i * t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]; simp
variable [CharZero L]
theorem w090558 {n : ℕ} (n0 : 0 < n) (h : (n : L) * a ∈ w377109 T) : a ∈ w377109 T := by
  have := mul_mem (w058158 T (n : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n0.ne')] at this

theorem w920816 (h1 : w047994) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {w : τ → L} {ν : ℕ} (hf : v071449 f Y)
    (w095620 : 0 < ν) (hν : ν ≤ 2 ^ Y) (hw : ∀ i, w134706 T (ν * w i) Y) : w134706 T (ν ^ Y * aeval w f) (2 * Y * Y + Y) := by
  have w619114 : ∀ i, w i ∈ w377109 T := fun i => w090558 w095620 (hw i).w564880
  refine ⟨?_, fun φ ρ hρ hT => ?_⟩
  · rw [f.as_sum, map_sum, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    have hd : ∑ i, μ i ≤ Y := by
      have := (le_totalDegree hμ).trans (h1 τ f _ _ hf).1
      rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hd
    have e : (ν : L) ^ Y * aeval w (monomial μ (f.coeff μ)) =
        ((f.coeff μ : ℤ) : L) * ν ^ r * ∏ i, (ν * w i) ^ μ i := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, hr]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_add, algebraMap_int_eq, eq_intCast]
      ring
    rw [e]
    exact mul_mem (mul_mem (intCast_mem _ _) (pow_mem (natCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hw i).1 _)
  · have b : ∀ i, ‖val φ (w i)‖ ≤ 2 ^ Y * ρ ^ Y := fun i => by
      have := (hw i).2 φ ρ hρ hT
      rw [v939105 φ (natCast_mem _ _) (w619114 i), v009364, norm_mul, Complex.norm_natCast] at this
      exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 w095620)).trans this
    have c := hf _ _ (one_le_mul_of_one_le_of_one_le (w755410 Y) (one_le_pow₀ hρ)) b
    rw [v939105 φ (pow_mem (natCast_mem _ _) _) (w713358 _ w619114 f), v855644 φ (natCast_mem _ _), v009364,
      w921950 φ w619114, norm_mul, norm_pow, Complex.norm_natCast]
    have d := w431789 hν
    calc _ ≤ ((2 : ℝ) ^ Y) ^ Y * (2 ^ Y * (2 ^ Y * ρ ^ Y) ^ Y) := by gcongr
      _ = 2 ^ (2 * Y * Y + Y) * ρ ^ (Y * Y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (by nlinarith)) (by positivity)

def w022064 (Y : ℕ) : ℕ := 2 * Y * Y + Y + 1 + Y * (Y * Y + Y) + Y

theorem w938261 (h1 : w047994) (h4 : w836303) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {τ : Type} [Fintype τ]
    {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d ν : ℕ} {w : τ → L} {s t : L} (hd : q.natDegree = d) (w492105 : d ≤ Y)
    (lc : q.coeff d = C N) (w314287 : N ≠ 0) (hq : ∀ k, v071449 (q.coeff k) Y) (w095620 : 0 < ν) (hν : ν ≤ 2 ^ Y)
    (hw : ∀ i, w134706 T (ν * w i) Y) (hs : w134706 T s Y) (s0 : (Polynomial.C s).coeff d = 0)
    (e : (q.map (w059768 w)).eval t = s) : w134706 T ((ν ^ Y * N.natAbs : ℕ) * t) (w022064 Y) := by
  have hN : w134706 T (N : L) Y := (w357067.v456241 N).mono (Nat.zero_le Y) (by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast w961414 (lc ▸ hq d))
  have hp := w316937 (w411683 (T := T) hν) Y
  obtain ⟨p, hp'⟩ : ∃ p, p = Polynomial.C ((ν : L) ^ Y) * (q.map (w059768 w) - Polynomial.C s) := ⟨_, rfl⟩
  have co : ∀ k, p.coeff k = ν ^ Y * aeval w (q.coeff k) + -(ν ^ Y * (Polynomial.C s).coeff k) := fun k => by
    rw [hp', Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_map, w576856]; ring
  have cd : p.coeff d = ν ^ Y * N := by rw [co, s0, lc]; simp
  have c0 : p.coeff d ≠ 0 := by
    rw [cd]; exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 w095620.ne')) (Int.cast_ne_zero.2 w314287)
  have nd : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (by
    rw [hp']
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le) c0
  have ld : p.leadingCoeff = ν ^ Y * N := by rw [Polynomial.leadingCoeff, nd, cd]
  have hc : ∀ k, w134706 T (p.coeff k) (2 * Y * Y + Y + 1) := fun k => by
    rw [co]
    refine w058717 (w920816 h1 (hq k) w095620 hν hw) (w663026 (w713040 hp (?_ : w134706 T _ Y)).v480196 (by nlinarith))
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hs, w120593]
  have w761550 : p.eval₂ (RingHom.id L) t = 0 := by
    rw [Polynomial.eval₂_id, hp', Polynomial.eval_mul, Polynomial.eval_sub, e, Polynomial.eval_C (a := s), sub_self,
      mul_zero]
  have key := (h4 σ L T hT (ν ^ Y * N * t) (2 * Y * Y + Y + 1 + Y * (Y * Y + Y)) _ (w755410 _)).2.1
    p.integralNormalization (Polynomial.monic_integralNormalization (by rintro rfl; exact c0 rfl))
    (ld ▸ Polynomial.integralNormalization_eval₂_eq_zero (RingHom.id L) w761550 fun _ h => h) fun k hk => by
      rw [Polynomial.natDegree_integralNormalization] at hk ⊢
      rw [Polynomial.integralNormalization_coeff_ne_natDegree hk.ne, ld]
      exact (w663026 (w713040 (hc k) (w316937 (w713040 hp hN) _)) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _)).mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  have w415429 : w134706 T (ν ^ Y * N * t) (w022064 Y) := key.mono (Nat.le_add_right _ _) (by
    rw [Polynomial.natDegree_integralNormalization, nd, w022064, pow_add _ _ Y, mul_comm]
    exact mul_le_mul_of_nonneg_left (w431789 (w492105.trans Nat.lt_two_pow_self.le)) (by positivity))
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg N
  · simpa using w415429
  · simpa using w415429.v480196
end

def w879198 {L : Type} [Field L] (K E : Set L) (n : ℕ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  Fintype.card ι ≤ n ∧ ∀ x ∈ E, ∃ c : ι → L, (∀ i, c i ∈ K) ∧ x = ∑ i, c i * b i
section
variable {L : Type} [Field L]
theorem w879198.mono {K K' E E' : Set L} {n n' : ℕ} (h : w879198 K E n) (hK : K ⊆ K') (hE : E' ⊆ E) (hn : n ≤ n') :
    w879198 K' E' n' := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  exact ⟨ι, _, b, h1.trans hn, fun x hx => (h2 x (hE hx)).imp fun c hc => ⟨fun i => hK (hc.1 i), hc.2⟩⟩
theorem w879198.trans {K E E' : Set L} {n n' : ℕ} (h : w879198 K E n) (h' : w879198 E E' n') : w879198 K E' (n' * n) := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  obtain ⟨ι', _, b', w860464, h2'⟩ := h'
  refine ⟨ι' × ι, inferInstance, fun p => b p.2 * b' p.1, by rw [Fintype.card_prod]; exact Nat.mul_le_mul w860464 h1,
    fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := h2' x hx
  choose d hd e using fun j => h2 (c j) (hc j)
  refine ⟨fun p => d p.1 p.2, fun p => hd _ _, ?_⟩
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by rw [e j, Finset.sum_mul]; simp only [mul_assoc]
variable {K : Type} [Field K] [Algebra K L]
theorem w389093 (E : IntermediateField K L) [FiniteDimensional K E] :
    w879198 (Set.range (algebraMap K L)) (E : Set L) (Module.finrank K E) := by
  refine ⟨Fin (Module.finrank K E), inferInstance, fun i => Module.finBasis K E i, by simp, fun x hx =>
    ⟨fun i => algebraMap K L ((Module.finBasis K E).repr ⟨x, hx⟩ i), fun i => ⟨_, rfl⟩, ?_⟩⟩
  have := congrArg E.val ((Module.finBasis K E).sum_repr ⟨x, hx⟩)
  rw [map_sum] at this
  simp only [map_smul] at this
  simp only [Algebra.smul_def] at this
  exact this.symm
theorem w768924 (E : IntermediateField K L) {n : ℕ} (h : w879198 (Set.range (algebraMap K L)) (E : Set L) n) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ n := by
  obtain ⟨ι, _, b, h1, h2⟩ := h
  have le : Subalgebra.toSubmodule E.toSubalgebra ≤ Submodule.span K (Set.range b) := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := h2 x hx
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hc i
    rw [← ha, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := FiniteDimensional.span_of_finite K (Set.finite_range b)
  exact ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ((finrank_range_le_card b).trans h1)⟩
theorem w947049 {p : Polynomial L} (p0 : p ≠ 0) (hc : ∀ k, p.coeff k ∈ Set.range (algebraMap K L)) {t : L}
    (ht : p.eval t = 0) :
    w879198 (Set.range (algebraMap K L)) (IntermediateField.adjoin K {t} : Set L) p.natDegree := by
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 hc)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [Polynomial.eval_map_algebraMap] at ht
  have hi : IsIntegral K t := IsAlgebraic.isIntegral ⟨q, q0, ht⟩
  have := IntermediateField.adjoin.finiteDimensional hi
  refine (w389093 _).mono subset_rfl subset_rfl ?_
  rw [IntermediateField.adjoin.finrank hi, Polynomial.natDegree_map]
  exact Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t q0 ht)
theorem w211486 (E : IntermediateField K L) : Set.range (algebraMap E L) = (E : Set L) := Subtype.range_coe
theorem w102670 {E : Subfield L} {s : Set L} (hK : ∀ a, algebraMap K L a ∈ E) (hs : s ⊆ E) :
    (IntermediateField.adjoin K s : Set L) ⊆ E :=
  IntermediateField.adjoin_le_iff (T := E.toIntermediateField hK).2 hs
theorem w115248 [Algebra.IsAlgebraic K L] {ι : Type} [Finite ι] (x : ι → L) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range x)) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
end
end w810138.w250134.w036596
