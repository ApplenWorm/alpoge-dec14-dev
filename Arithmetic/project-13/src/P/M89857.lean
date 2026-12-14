import P.M81933
import P.M12801

noncomputable section
namespace w439130.w078010.w485582
open w439130.V.v748001 (w714333 w130144 w800262)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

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

theorem w156767 (hL : w800262) (w : η → WittVector p S) {η' : Type}
    (y : η' → WittVector p S)
    {c : ℕ} (h : ∀ l, w130144 p K n w c (y l)) (k : ℝ) : w714333 p K n y k ≤
        w714333 p K n w (c * k) :=
  (hL p K n η S w).2.2.2.2.2.2.2 η' y c k h

theorem w796526 (hL : w800262) (w : η → WittVector p S) {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S}
    (ha : w130144 p K n w c a) : w130144 p K n w c' a := fun j hj =>
  w251555 hL w (by gcongr) (ha j hj)

theorem w663776 (hL : w800262) (w : η → WittVector p S) (c : ℕ) (z : ℤ) :
    w130144 p K n w c (z : WittVector p S) :=
  w796526 hL w (Nat.cast_nonneg c) ((hL p K n η S w).2.2.2.2.1 z)

theorem w390933 (hL : w800262) (w : η → WittVector p S) (c : ℕ) :
    w130144 p K n w c (0 : WittVector p S) := by
  simpa using w663776 (K := K) hL w c 0

theorem w486175 (hL : w800262) (w : η → WittVector p S) (c : ℕ) :
    w130144 p K n w c (1 : WittVector p S) := by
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
    {f : ι → WittVector p S} (h : ∀ i ∈ s, w130144 p K n w c (f i)) :
        w130144 p K n w c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w390933 hL w c
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w169499 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w174894 (hL : w800262) (w : η → WittVector p S) {ι : Type} (s : Finset ι) {c : ι → ℕ}
    {f : ι → WittVector p S} (h : ∀ i ∈ s, w130144 p K n w (c i) (f i)) :
    w130144 p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w486175 hL w 0
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact w385127 hL w (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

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

theorem w319196 (hL : w800262) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
    (M : Matrix ι ι (WittVector p S)) (h : ∀ i j, w130144 p K n w c (M i j)) :
    w130144 p K n w (Fintype.card ι * c : ℕ) M.det := by
  rw [Matrix.det_apply]
  refine w475776 hL w _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have h1 := w385127 hL w (w663776 (K := K) hL w 0 (Equiv.Perm.sign σ : ℤ))
    (w216139 hL w Finset.univ fun i _ => h (σ i) i)
  simpa [Finset.card_univ] using h1

theorem w619087 (hL : w800262) (w : η → WittVector p S) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : ℕ}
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

theorem w099385 (hL : w800262) (w : η → WittVector p S) (hn : 0 < n) (l : η)
    (k : ℕ) :
    (w l).coeff 0 ^ k ∈ w714333 p K n w k := by
  simpa using w115614 hL w (w929875 hL w hn l) k

theorem w494213 {a a' : WittVector p S} (h : a * a' = 1) :
    a.coeff 0 * a'.coeff 0 = 1 := by
  rw [← WittVector.mul_coeff_zero, h, WittVector.one_coeff_zero]

theorem w462210 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ}
    {a b : WittVector p S}
    (ha : w575651 p m K w c a) (hb : w575651 p m K w c' b) :
        w575651 p m K w (c + c') (a * b) := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  obtain ⟨hb, b', w917417, hb'⟩ := hb
  exact ⟨w385127 hL w ha hb, a' * b', by rw [mul_mul_mul_comm, w824370, w917417, one_mul],
      w385127 hL w ha' hb'⟩

theorem w629310 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (ha : w575651 p m K w c a) (k : ℕ) : w575651 p m K w (k * c) (a ^ k) := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  exact ⟨w718207 hL w ha k, a' ^ k, by rw [← mul_pow, w824370, one_pow], w718207 hL w ha' k⟩

theorem w073620 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {c c' : ℕ} (h : c ≤ c')
    {a : WittVector p S} (ha : w575651 p m K w c a) : w575651 p m K w c' a := by
  obtain ⟨ha, a', w824370, ha'⟩ := ha
  exact ⟨w796526 hL w (by exact_mod_cast h) ha, a', w824370,
      w796526 hL w (by exact_mod_cast h) ha'⟩

omit [CharP K p] in
theorem w330161 {m : ℕ} {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S}
    (ha : w575651 p m K w c a) : IsUnit (a.coeff 0) := by
  obtain ⟨-, a', w824370, -⟩ := ha
  have h := w494213 w824370
  exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem w203399 (hL : w800262) (w : η → WittVector p S) {ι κ μ : Type} [Fintype κ]
    {c c' : ℕ}
    (A : Matrix ι κ (WittVector p S)) (B : Matrix κ μ (WittVector p S))
    (hA : ∀ i k, w130144 p K n w c (A i k))
    (hB : ∀ k j, w130144 p K n w c' (B k j)) (i : ι) (j : μ) :
        w130144 p K n w (c + c' : ℕ) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact w475776 hL w _ fun k _ => w385127 hL w (hA i k) (hB k j)

theorem w145138 (hL : w800262) {m : ℕ} (w : η → WittVector p S) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] {c c₀ : ℕ} (M : Matrix ι ι (WittVector p S))
    (h : ∀ i j, w130144 p K (m + 1) w c (M i j))
    (hd : w575651 p m K w c₀ M.det) : ∃ N : Matrix ι ι (WittVector p S), M * N = 1 ∧ N * M = 1 ∧
      ∀ i j, w130144 p K (m + 1) w (c₀ + Fintype.card ι * c : ℕ) (N i j) := by
  obtain ⟨-, d', w223204, hd'⟩ := hd
  refine ⟨d' • M.adjugate, ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm, w223204, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, w223204, one_smul]
  · rw [Matrix.smul_apply, smul_eq_mul]
    exact w385127 hL w hd' (w619087 hL w M h i j)

end w439130.w078010.w485582

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144 w800262)
open w439130.w078010.w485582

namespace w024490

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

theorem w434571 {ι : Type} [Fintype ι] (hL : w800262) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, w575651 p m K w c (f i)) :
    w575651 p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact w216139 hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact w216139 hL w Finset.univ fun i _ => hf' i

theorem w911949 {N : ℕ} (hL : w800262) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, w130144 p K (m + 1) w c (a i k)) (hd : ∀ i, w575651 p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, w130144 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have w557112 : w575651 p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := w434571 hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := w145138 hL w a h w557112
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem v498324 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) =
        2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end w024490

open w024490 in
theorem w906637 : w024490 := by
  intro hL lin w249014 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB
      I hI w795580
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.w849280
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, w604799⟩ := hC.w117456
  obtain ⟨-, -, w316654⟩ := w604799 f
  obtain ⟨-, w579418, hfr, -⟩ := w316654 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨w573381, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have w004956 : w575651 p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', w573381⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, w130144 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have w477261 : ∀ i k, w130144 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact w796526 hL w (by exact_mod_cast Nat.add_le_add_left
                                 (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (w385127 hL w (hb (i, k)) (w718207 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, w575651 p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact w073620 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (w462210 hL w ((hU j).2 f i) (w629310 hL w w004956 (P.σ j i)))
  have w631905 : a.BlockTriangular id := fun i k hki => by
    rw [ha, w579418 (i, k) hki, zero_mul]
  obtain ⟨M, haM, w245137, hM⟩ := w911949 hL w a w631905 w477261 hdiag
  have w333519 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by
    rw [← mul_pow, hvv', one_pow]
  have hcol : P.w046266 z j = P.w667821 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [w308973.w046266, w308973.w667821, Matrix.mul_apply, ha]
    calc z.x l * P.v761929 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.v761929 z j l k) := by
          linear_combination (-(z.x l * P.v761929 z j l k *
              (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.v761929 z j l k * w333519 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have w003287 : P.w667821 z j f = P.w046266 z j * M := by
    rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := w249014 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.w046266 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => w245137 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 w795580)
  rw [w003287]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (w251555 hL w ?_) key
  exact_mod_cast v498324 (s := s) (r := r) (by omega) (by omega)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w137077

theorem w657401 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem w103995 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 1 ≤ Γ) (I : v174850 fun _ : κ => m + 1) :
    Finsupp.weight (fun v : v973332 (fun _ : κ => m + 1) => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
  have w573381 : v.1.2 < m + 1 := v.2
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem w036790 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (J : ℝ → Submodule K S)
    (h1 : (1 : S) ∈ J 0) (hmul : ∀ a b (y z : S), y ∈ J a → z ∈ J b → y * z ∈ J (a + b))
    (f : σ → S) (r : σ → ℝ) (hf : ∀ v, f v ∈ J (r v)) (b : σ →₀ ℕ) :
    b.prod (fun v e => f v ^ e) ∈ J (∑ v ∈ b.support, (b v : ℝ) * r v) := by
  classical
  have w462571 : ∀ v (e : ℕ), f v ^ e ∈ J (e * r v) := by
    intro v e
    induction e with
    | zero => simpa using h1
    | succ n ih =>
      rw [pow_succ]
      convert hmul _ _ _ _ ih (hf v) using 2
      push_cast
      ring
  unfold Finsupp.prod
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | insert v s w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact hmul _ _ _ _ (w462571 v (b v)) ih

end w137077

open w137077 in
theorem w076949 : w137077 := by
  intro w862524 w274997 p hp m Γ θ c d K S ι κ η _ _ _ _ _ _ Q x ν a A w 𝔅 hΓ ha hA hB I hI hd
  obtain ⟨M, hM, hM'⟩ := w274997 p m Γ K κ κ (by omega)
  obtain ⟨hmono, h1, hmul, -, -, -, -, -⟩ := w862524 p K (m + 1) η S w
  rw [(hM' S a I).1 ι x ν Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  set f : v973332 (fun _ : κ × κ => m + 1) → S :=
    fun v => (a v.1.1.1 v.1.1.2).coeff v.1.2 with hf
  have w000881 : ∀ P, ev K (fun _ : κ × κ => m + 1) (fun q => a q.1 q.2) P = aeval f P := fun _ => rfl
  rw [w000881, (M I' I).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [aeval_monomial]
  by_cases w373821 : ∃ v ∈ b.support, v.1.1.1 ∉ A ∧ v.1.1.2 ∈ A
  · obtain ⟨v, w573381, hi, hk⟩ := w373821
    have hz : b.prod (fun v e => f v ^ e) = 0 := by
      refine Finset.prod_eq_zero w573381 ?_
      simp [f, hA _ _ hi hk, Finsupp.mem_support_iff.mp w573381]
    simp [hz]
  push Not at w373821
  obtain ⟨w908846, hcol, hidx⟩ := hM I' I b hb
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have w579418 : ∀ i k, i ∉ A → k ∈ A → w731930 p b (i, k) = 0 := by
    intro i k hi hk
    simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    refine Finset.sum_eq_zero fun v w573381 => ?_
    split_ifs with h
    · exact absurd (h ▸ hk) (w373821 v w573381 (h ▸ hi))
    · simp
  have w703229 : Finsupp.weight (fun v : v973332 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b
      = Finsupp.weight (fun v : v973332 (fun _ : κ => m + 1) => p ^ v.1.2) I := by
    rw [← w657401, ← w657401, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hcol k
  have w694585 := w103995 (p := p) (m := m) (Γ := Γ) (by omega) I
  refine Submodule.mul_mem_mul (hB I' (by omega) ?_) ?_
  · calc ∑ i ∈ Aᶜ, w731930 p I' i = ∑ i ∈ Aᶜ, ∑ k ∈ Aᶜ, w731930 p b (i, k) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← w908846 i, ← Finset.sum_add_sum_compl A,
            Finset.sum_eq_zero fun k hk => w579418 i k (Finset.mem_compl.mp hi) hk, zero_add]
      _ ≤ ∑ i, ∑ k ∈ Aᶜ, w731930 p b (i, k) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ k ∈ Aᶜ, w731930 p I k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => hcol k
      _ < d := hd
  · rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    have w728137 := w036790 (w714333 p K (m + 1) w) h1 hmul f
      (fun v => (c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1)) (fun v => ha _ _ _ v.2) b
    refine hmono ?_ w728137
    have hsum : ∑ v ∈ b.support, (b v : ℝ) * ((c : ℝ) * p ^ (v.1.2 + 1) / p ^ (m + 1))
        = c * (Finsupp.weight (fun v : v973332 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℕ) /
            p ^ m := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [pow_succ, pow_succ]
      field_simp
    have hle : (Finsupp.weight (fun v : v973332 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b : ℝ) ≤
        θ * p ^ m := by
      exact_mod_cast (by omega : Finsupp.weight
                           (fun v : v973332 (fun _ : κ × κ => m + 1) => p ^ v.1.2) b ≤ θ * p ^ m)
    rw [hsum, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
    push_cast
    linarith

end w439130.w078010

end
