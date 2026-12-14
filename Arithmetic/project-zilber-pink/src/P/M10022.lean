import P.M95596

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open MvPolynomial

variable {σ L : Type} [Field L]

theorem w521119 {s : Set L} {a : L} : a ∈ IC s ↔ ∀ O : ValuationSubring L, (∀ x ∈ s, x ∈ O) → a ∈ O := by
  rw [IC, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  exact ⟨fun h O hO => h ⟨O, hO⟩, fun h O => h O.1 O.2⟩

theorem w563759 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    a ∈ IC (Set.range j) ↔ j.IsIntegralElem a := by
  have e : Subring.closure (Set.range j) = j.range := by rw [← RingHom.coe_range, Subring.closure_eq]
  unfold IC; rw [e]
  have hc : (algebraMap j.range L).comp j.rangeRestrict = j := rfl
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.rangeRestrict)
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ j.rangeRestrict_surjective p)) hp
    refine ⟨q, hm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hc] at h
    exact h
  · rintro ⟨p, hp, h⟩
    exact ⟨p.map j.rangeRestrict, hp.map _, by rw [Polynomial.eval₂_map, hc]; exact h⟩

theorem w912447 {R : Type} [CommRing R] (j : R →+* L) {a : L} :
    j.IsIntegralElem a ↔ ∀ O : ValuationSubring L, (∀ x, j x ∈ O) → a ∈ O := by
  rw [← w563759, w521119]; simp only [Set.forall_mem_range]

theorem w034976 {T : σ → L} {a : L} : a ∈ w455416 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → a ∈ O := by
  rw [w455416, w521119]; simp only [Set.forall_mem_range]

theorem w160371 {T : σ → L} {a : L} :
    a ∈ w377109 T ↔ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → a ∈ O := by
  rw [w377109, w521119]
  refine forall_congr' fun O => ⟨fun h h1 h2 => h ?_, fun h h1 => h (fun i => h1 _ (.inl ⟨i, rfl⟩)) fun q => h1 _ (.inr ⟨q, rfl⟩)⟩
  rintro x (⟨i, rfl⟩ | ⟨q, rfl⟩)
  exacts [h1 i, h2 q]

theorem w727165 {T : σ → L} {a : L} (h : a ∈ w455416 T) : a ∈ w377109 T := w160371.2 fun O h1 _ => w034976.1 h O h1
theorem w237514 (T : σ → L) (i : σ) : T i ∈ w455416 T := w034976.2 fun _ h => h i
theorem w113124 (T : σ → L) (i : σ) : T i ∈ w377109 T := w727165 (w237514 T i)
theorem w058158 (T : σ → L) (q : ℚ) : (q : L) ∈ w377109 T := w160371.2 fun _ _ h => h q

theorem w713358 {S : Type} [SetLike S L] [SubringClass S L] (A : S) {x : σ → L} (hx : ∀ i, x i ∈ A)
    (f : MvPolynomial σ ℤ) : aeval x f ∈ A := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem A a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)

@[simp] theorem w576856 (T : σ → L) (f : MvPolynomial σ ℤ) : w059768 T f = aeval T f := rfl

theorem w925199 {T : σ → L} {a : L} : a ∈ w455416 T ↔ (w059768 T).IsIntegralElem a := by
  rw [w034976, w912447]
  exact forall_congr' fun O => ⟨fun h h1 => h fun i => by simpa using h1 (X i), fun h h1 => h fun f => w713358 O h1 f⟩

theorem w503897 (O : ValuationSubring L) {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ O) {a : L}
    (h : p.eval a = 0) : a ∈ O := by
  have : O.subtype.IsIntegralElem a := by
    obtain ⟨q, hq, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := O.subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    exact ⟨q, hm, by rw [← Polynomial.eval_map, hq, h]⟩
  exact (w912447 _).1 this O fun x => x.2

theorem w691011 {s : Set L} {p : Polynomial L} (hp : p.Monic) (hc : ∀ k, p.coeff k ∈ IC s) {a : L}
    (h : p.eval a = 0) : a ∈ IC s :=
  w521119.2 fun O hO => w503897 O hp (fun k => w521119.1 (hc k) O hO) h

theorem w961592 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ w455416 T) : g a ∈ w455416 T :=
  w034976.2 fun O h1 => ValuationSubring.mem_comap.1 <| w034976.1 h (O.comap g) fun i =>
    ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i)

theorem w132351 {T : σ → L} (g : L →+* L) (hg : ∀ i, g (T i) = T i) {a : L} (h : a ∈ w377109 T) : g a ∈ w377109 T :=
  w160371.2 fun O h1 h2 => ValuationSubring.mem_comap.1 <| w160371.1 h (O.comap g)
    (fun i => ValuationSubring.mem_comap.2 (by rw [hg]; exact h1 i))
    fun q => ValuationSubring.mem_comap.2 (by rw [map_ratCast]; exact h2 q)

section val
variable {F : Type} [Field F] {A : Subring L} (φ : A →+* F) {a b : L}
theorem w273828 (h : a ∈ A) : val φ a = φ ⟨a, h⟩ := dif_pos h
@[simp] theorem v013988 (x : A) : val φ (x : L) = φ x := dif_pos x.2
theorem v854966 (ha : a ∈ A) (hb : b ∈ A) : val φ (a + b) = val φ a + val φ b := by
  rw [w273828 φ ha, w273828 φ hb, ← map_add]; exact w273828 φ (add_mem ha hb)
theorem v939105 (ha : a ∈ A) (hb : b ∈ A) : val φ (a * b) = val φ a * val φ b := by
  rw [w273828 φ ha, w273828 φ hb, ← map_mul]; exact w273828 φ (mul_mem ha hb)
theorem v701206 (ha : a ∈ A) (hb : b ∈ A) : val φ (a - b) = val φ a - val φ b := by
  rw [w273828 φ ha, w273828 φ hb, ← map_sub]; exact w273828 φ (sub_mem ha hb)
theorem v286949 (ha : a ∈ A) : val φ (-a) = -val φ a := by
  rw [w273828 φ ha, ← map_neg]; exact w273828 φ (neg_mem ha)
theorem v855644 (ha : a ∈ A) (n : ℕ) : val φ (a ^ n) = val φ a ^ n := by
  rw [w273828 φ ha, ← map_pow]; exact w273828 φ (pow_mem ha n)
@[simp] theorem v767216 : val φ 0 = 0 := by rw [← map_zero φ]; exact w273828 φ (zero_mem A)
@[simp] theorem v511997 : val φ 1 = 1 := by rw [← map_one φ]; exact w273828 φ (one_mem A)
@[simp] theorem v245946 (n : ℤ) : val φ (n : L) = n := by
  rw [← map_intCast φ n]; exact w273828 φ (intCast_mem A n)
@[simp] theorem v009364 (n : ℕ) : val φ (n : L) = n := by
  rw [← map_natCast φ n]; exact w273828 φ (natCast_mem A n)
theorem v082918 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∑ i ∈ s, f i) = ∑ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, v854966 φ (h i (Finset.mem_insert_self _ _)) (sum_mem h'), ih h']
theorem w427006 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, f i ∈ A) :
    val φ (∏ i ∈ s, f i) = ∏ i ∈ s, val φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h' : ∀ k ∈ s, f k ∈ A := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, v939105 φ (h i (Finset.mem_insert_self _ _)) (prod_mem h'), ih h']
theorem w921950 {x : σ → L} (hx : ∀ i, x i ∈ A) (f : MvPolynomial σ ℤ) :
    val φ (aeval x f) = aeval (fun i => val φ (x i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, v854966 φ (w713358 A hx p) (w713358 A hx q), hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, v939105 φ (w713358 A hx p) (hx i), hp]
end val

theorem w006661 {x B B' ρ : ℝ} {D D' : ℕ} (h0 : 0 ≤ x) (h : x ≤ B * ρ ^ D) (hρ : 1 ≤ ρ) (hD : D ≤ D') (hB : B ≤ B') :
    x ≤ B' * ρ ^ D' := by
  have hp : 0 < ρ ^ D := pow_pos (by linarith) D
  have hB0 : 0 ≤ B := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) hp
    linarith
  exact h.trans (mul_le_mul hB (pow_le_pow_right₀ hρ hD) hp.le (hB0.trans hB))

theorem w267958 {x y : ℂ} {B B' ρ : ℝ} {D D' : ℕ} (h : ‖x‖ ≤ B * ρ ^ D) (h' : ‖y‖ ≤ B' * ρ ^ D') :
    ‖x * y‖ ≤ B * B' * ρ ^ (D + D') := by
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)

namespace w418758
variable {f g : MvPolynomial σ ℤ} {D D' : ℕ} {B B' : ℝ}
theorem mono (h : w418758 f D B) (hD : D ≤ D') (hB : B ≤ B') : w418758 f D' B' :=
  fun t ρ h1 h2 => w006661 (norm_nonneg _) (h t ρ h1 h2) h1 hD hB
theorem v479103 (h : w418758 f D B) : 0 ≤ B := by
  have := (norm_nonneg _).trans (h 0 1 le_rfl (by simp)); simpa using this
theorem add (h : w418758 f D B) (h' : w418758 g D B') : w418758 (f + g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem v121055 (h : w418758 f D B) (h' : w418758 g D B') : w418758 (f - g) D (B + B') := fun t ρ h1 h2 => by
  rw [map_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h t ρ h1 h2) (h' t ρ h1 h2))
theorem mul (h : w418758 f D B) (h' : w418758 g D' B') : w418758 (f * g) (D + D') (B * B') := fun t ρ h1 h2 => by
  rw [map_mul]; exact w267958 (h t ρ h1 h2) (h' t ρ h1 h2)
theorem X (i : σ) : w418758 (X i) 1 1 := fun t ρ _ h2 => by simpa using h2 i
theorem C (n : ℤ) : w418758 (C n : MvPolynomial σ ℤ) 0 |(n : ℝ)| := fun t ρ _ _ => by simp
theorem v122109 : w418758 (1 : MvPolynomial σ ℤ) 0 1 := fun t ρ _ _ => by simp
theorem pow (h : w418758 f D B) (n : ℕ) : w418758 (f ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using v122109
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem v078602 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, w418758 (f i) D B) :
    w418758 (∑ i ∈ s, f i) D (s.card * B) := fun t ρ h1 h2 => by
  rw [map_sum, mul_assoc, ← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => h i hi t ρ h1 h2)
theorem comp {τ : Type} {x : σ → MvPolynomial τ ℤ} {E : ℕ} {W : ℝ} (h : w418758 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, w418758 (x i) E W) : w418758 (aeval x f) (E * D) (B * W ^ D) := fun t ρ h1 h2 => by
  have := h (fun i => aeval t (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
    fun i => hx i t ρ h1 h2
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← comp_aeval_apply] at this
  exact this
end w418758

namespace w357067
variable {T : σ → L} {a b : L} {D D' : ℕ} {B B' : ℝ}
theorem w564880 (h : w357067 T a D B) : a ∈ w377109 T := w727165 h.1
theorem mono (h : w357067 T a D B) (hD : D ≤ D') (hB : B ≤ B') : w357067 T a D' B' :=
  ⟨h.1, fun φ ρ h1 h2 => w006661 (norm_nonneg _) (h.2 φ ρ h1 h2) h1 hD hB⟩
theorem add (h : w357067 T a D B) (h' : w357067 T b D B') : w357067 T (a + b) D (B + B') :=
  ⟨add_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [v854966 φ h.w564880 h'.w564880, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem v121055 (h : w357067 T a D B) (h' : w357067 T b D B') : w357067 T (a - b) D (B + B') :=
  ⟨sub_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [v701206 φ h.w564880 h'.w564880, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2))⟩
theorem v480196 (h : w357067 T a D B) : w357067 T (-a) D B :=
  ⟨neg_mem h.1, fun φ ρ h1 h2 => by rw [v286949 φ h.w564880, norm_neg]; exact h.2 φ ρ h1 h2⟩
theorem mul (h : w357067 T a D B) (h' : w357067 T b D' B') : w357067 T (a * b) (D + D') (B * B') :=
  ⟨mul_mem h.1 h'.1, fun φ ρ h1 h2 => by
    rw [v939105 φ h.w564880 h'.w564880]; exact w267958 (h.2 φ ρ h1 h2) (h'.2 φ ρ h1 h2)⟩
theorem v122109 : w357067 T 1 0 1 := ⟨one_mem _, fun φ ρ _ _ => by simp⟩
theorem v456241 (n : ℤ) : w357067 T (n : L) 0 |(n : ℝ)| := ⟨intCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem natCast (n : ℕ) : w357067 T (n : L) 0 n := ⟨natCast_mem _ n, fun φ ρ _ _ => by simp⟩
theorem v910903 (i : σ) : w357067 T (T i) 1 1 := ⟨w237514 T i, fun φ ρ _ h2 => by simpa using h2 i⟩
theorem pow (h : w357067 T a D B) (n : ℕ) : w357067 T (a ^ n) (n * D) (B ^ n) := by
  induction n with
  | zero => simpa using v122109
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact ih.mul h
theorem v078602 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, w357067 T (f i) D B) :
    w357067 T (∑ i ∈ s, f i) D (s.card * B) :=
  ⟨sum_mem fun i hi => (h i hi).1, fun φ ρ h1 h2 => by
    rw [v082918 φ s fun i hi => (h i hi).w564880, mul_assoc, ← nsmul_eq_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2 φ ρ h1 h2)⟩
theorem v227210 {ι : Type} (s : Finset ι) {f : ι → L} (h : ∀ i ∈ s, w357067 T (f i) D B) :
    w357067 T (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v122109
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', Nat.succ_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem comp {τ : Type} {f : MvPolynomial τ ℤ} {x : τ → L} {E : ℕ} {W : ℝ} (h : w418758 f D B) (hW : 1 ≤ W)
    (hx : ∀ i, w357067 T (x i) E W) : w357067 T (aeval x f) (E * D) (B * W ^ D) :=
  ⟨w713358 _ (fun i => (hx i).1) f, fun φ ρ h1 h2 => by
    have := h (fun i => val φ (x i)) (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ h1))
      fun i => (hx i).2 φ ρ h1 h2
    rw [mul_pow, ← pow_mul, ← mul_assoc] at this
    rw [w921950 φ fun i => (hx i).w564880]
    exact this⟩
theorem v185148 {f : MvPolynomial σ ℤ} (h : w418758 f D B) : w357067 T (aeval T f) D B := by
  simpa using comp h le_rfl (v910903 (T := T))
theorem map (h : w357067 T a D B) (g : L →+* L) (hg : ∀ i, g (T i) = T i) : w357067 T (g a) D B := by
  refine ⟨w961592 g hg h.1, fun φ ρ h1 h2 => ?_⟩
  have e : ∀ b ∈ w377109 T, val (φ.comp (g.restrict (w377109 T) (w377109 T) fun x hx => w132351 g hg hx)) b = val φ (g b) :=
    fun b hb => by rw [w273828 _ hb, w273828 _ (w132351 g hg hb)]; rfl
  rw [← e a h.w564880]
  exact h.2 _ ρ h1 fun i => by rw [e _ (w113124 T i), hg]; exact h2 i
end w357067

section
variable [CharZero L] {T : σ → L}
theorem w176578 (T : σ → L) (i : σ) : T i ∈ v436134 T := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
theorem w521144 (g : L ≃ₐ[v436134 T] L) (i : σ) : g (T i) = T i := g.commutes ⟨T i, w176578 T i⟩
theorem w357067.v905798 {a : L} {D : ℕ} {B : ℝ} (h : w357067 T a D B) (g : L ≃ₐ[v436134 T] L) : w357067 T (g a) D B :=
  h.map (g : L →+* L) (w521144 g)
theorem w297603 (h : AlgebraicIndependent ℚ T) : Function.Injective (w059768 T) :=
  algebraicIndependent_iff_injective_aeval.1 (h.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int)
end

end w810138.w250134
