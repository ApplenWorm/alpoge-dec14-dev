import P.M55994

noncomputable section
namespace w439130.w078010.w485582
open w439130.V.v748001 (w714333 w130144 w800262)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem w251555 (hL : w800262) (w : η → WittVector p S) {k k' : ℝ} (h : k ≤ k') :
    w714333 p K n w k ≤ w714333 p K n w k' :=
  (hL p K n η S w).1 h

theorem w346921 (hL : w800262) (w : η → WittVector p S) {a b : ℝ} {y z : S}
    (hy : y ∈ w714333 p K n w a) (hz : z ∈ w714333 p K n w b) : y * z ∈ w714333 p K n w (a + b) :=
  (hL p K n η S w).2.2.1 a b y z hy hz

theorem w115614 (hL : w800262) (w : η → WittVector p S) {a : ℝ} {y : S}
    (hy : y ∈ w714333 p K n w a) : ∀ k : ℕ, y ^ k ∈ w714333 p K n w (k * a)
  | 0 => by simpa using (hL p K n η S w).2.1
  | k + 1 => by
    have e : ((k + 1 : ℕ) : ℝ) * a = k * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact w346921 hL w (w115614 hL w hy k) hy

theorem w156767 (hL : w800262) (w : η → WittVector p S) {η' : Type} (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, w130144 p K n w c (y l)) (k : ℝ) : w714333 p K n y k ≤ w714333 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem w796526 (hL : w800262) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c') {a : WittVector p S}
    (ha : w130144 p K n w c a) : w130144 p K n w c' a := fun j hj =>
  w251555 hL w (by gcongr) (ha j hj)

theorem w663776 (hL : w800262) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    w130144 p K n w c (z : WittVector p S) :=
  w796526 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem w390933 (hL : w800262) (w : η → WittVector p S) (c : ℕ) : w130144 p K n w c (0 : WittVector p S) := by
  simpa using w663776 (K := K) hL w c 0

theorem w486175 (hL : w800262) (w : η → WittVector p S) (c : ℕ) : w130144 p K n w c (1 : WittVector p S) := by
  simpa using w663776 (K := K) hL w c 1

theorem w976244 (hL : w800262) (w : η → WittVector p S) (l : η) : w130144 p K n w 1 (w l) :=
  (hL p K n η S w).2.2.2.1 l

theorem w169499 (hL : w800262) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n w c a) (hb : w130144 p K n w c b) : w130144 p K n w c (a + b) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a b ha hb).1

theorem w137287 (hL : w800262) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : w130144 p K n w c a) : w130144 p K n w c (-a) :=
  ((hL p K n η S w).2.2.2.2.2.1 c a a ha ha).2

theorem w894542 (hL : w800262) (w : η → WittVector p S) {c : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n w c a) (hb : w130144 p K n w c b) : w130144 p K n w c (a - b) := by
  rw [sub_eq_add_neg]
  exact w169499 hL w ha (w137287 hL w hb)

theorem w385127 (hL : w800262) (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : w130144 p K n w c a) (hb : w130144 p K n w c' b) : w130144 p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

theorem w475776 (hL : w800262) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, w130144 p K n w c (f i)) : w130144 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w390933 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w169499 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w174894 (hL : w800262) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, w130144 p K n w (c i) (f i)) :
    w130144 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w486175 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w385127 hL w (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w216139 (hL : w800262) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, w130144 p K n w c (f i)) :
    w130144 p K n w (s.card * c : ℕ) (∏ i ∈ s, f i) := by
  have e : s.card * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
  rw [e]
  exact w174894 hL w s h

theorem w718207 (hL : w800262) (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : w130144 p K n w c a) : ∀ k : ℕ, w130144 p K n w (k * c : ℕ) (a ^ k)
  | 0 => by simpa using w486175 hL w 0
  | k + 1 => by
    have e : (k + 1) * c = k * c + c := by ring
    rw [pow_succ, e]
    exact w385127 hL w (w718207 hL w ha k) ha

theorem w319196 (hL : w800262) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, w130144 p K n w c (M i j)) :
    w130144 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine w475776 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := w385127 hL w (w663776 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (w216139 hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem w619087 (hL : w800262) (w : η → WittVector p S) {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, w130144 p K n w c (M i j)) (i j : ι) :
    w130144 p K n w (Fintype.card ι * c : ℕ) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine w319196 hL w _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact w486175 hL w c
    · exact w390933 hL w c
  · exact h a b

omit [CharP K p] in
theorem w816141 {w : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (ha : w130144 p K n w c a) : w130144 p K n w c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact ha 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]
    exact Submodule.zero_mem _

theorem w929875 (hL : w800262) (w : η → WittVector p S) (hn : 0 < n) (l : η) :
    (w l).coeff 0 ∈ w714333 p K n w 1 := by
  refine w251555 hL w ?_ (w976244 hL w l 0 hn)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_mul, zero_add, pow_one, div_le_one (by positivity)]
  exact le_self_pow₀ hp (by omega)

theorem w099385 (hL : w800262) (w : η → WittVector p S) (hn : 0 < n) (l : η) (k : ℕ) :
    (w l).coeff 0 ^ k ∈ w714333 p K n w k := by
  simpa using w115614 hL w (w929875 hL w hn l) k

theorem w494213 {a a' : WittVector p S} (h : a * a' = 1) : a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem w462210 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} {a b : WittVector p S}
    (ha : w575651 p m K w c a) (hb : w575651 p m K w c' b) : w575651 p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  obtain ⟨hb, b', w917417, hb'⟩ := hb
  exact ⟨w385127 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, w824370, w917417, one_mul], w385127 hL w ha' hb'⟩

theorem w629310 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : w575651 p m K w c a) (k : ℕ) : w575651 p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  exact ⟨w718207 hL w ha k, a' ^ k, by rw [← mul_pow, w824370, one_pow], w718207 hL w ha' k⟩

theorem w073620 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : w575651 p m K w c a) : w575651 p m K w c' a := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  exact ⟨w796526 hL w (by exact_mod_cast h) ha, a', w824370, w796526 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem w330161 {m : ℕ} {w : η → WittVector p S} {c : ℕ} {a : WittVector p S}
    (ha : w575651 p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', w824370, -⟩ := ha
  have h := w494213 w824370
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem w203399 (hL : w800262) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ] {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S)) (hA : ∀ i k, w130144 p K n w c (A i k))
    (hB : ∀ k j, w130144 p K n w c' (B k j)) (i : ι) (j : μ) : w130144 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact w475776 hL w _ fun k _ => w385127 hL w (hA i k) (hB k j)

theorem w145138 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, w130144 p K (m + 1) w c (M i j))
    (hd : w575651 p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, w130144 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', w223204, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, w223204, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, w223204, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact w385127 hL w hd' (w619087 hL w M h i j)

end w439130.w078010.w485582
