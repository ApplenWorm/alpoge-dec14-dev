module
public import P.M16056
public import P.M01572
import P.M60803

@[expose] public section

noncomputable section
namespace w387988.w897473.w785108
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 w387988.w897473 Finset

def w241222 (I : ℕ) : ℕ := (I + 10) ^ 10

theorem w191102 (hB : w450958) {σ τ : Type} :
    (∀ {g g' : ℕ} {p : MvPolynomial σ ℤ}, g ≤ g' → v992012 g p → v992012 g' p) ∧
    (∀ {g : ℕ}, v992012 g (0 : MvPolynomial σ ℤ)) ∧ (∀ i : σ, v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ}, 1 ≤ g → v992012 g (1 : MvPolynomial σ ℤ)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, v992012 g p → v992012 g (-p)) ∧
    (∀ {g : ℕ} {p q : MvPolynomial σ ℤ}, v992012 g p → v992012 g q → v992012 (g + 1) (p + q)) ∧
    (∀ {g g' : ℕ} {p q : MvPolynomial σ ℤ}, v992012 g p → v992012 g' q → v992012 (g + g') (p * q)) ∧
    (∀ {g : ℕ} {p : MvPolynomial σ ℤ}, v992012 g p → ∀ f : σ → τ, v992012 g (MvPolynomial.rename f p)) := by
  refine ⟨fun hg h => (hB σ τ _ _ _ 0).1 hg h, (hB σ τ _ 0 0 0).2.1, (hB σ τ 0 0 0 0).2.2.1,
    fun hg => ?_, fun h => (hB σ τ _ 0 _ 0).2.2.2.2.1 h, fun hp hq => (hB σ τ _ 0 _ _).2.2.2.2.2.1 hp hq,
    fun hp hq => (hB σ τ _ _ _ _).2.2.2.2.2.2.1 hp hq, fun h f => (hB σ τ _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 h f⟩
  rw [← MvPolynomial.C_1]
  exact (hB σ τ _ 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.zero_le _)))

theorem w512700 {τ L : Type} [CommRing L] {g : ℕ} (w : τ → L) {u : L}
    (a b : MvPolynomial τ ℤ) (ha : v992012 g a) (hb : v992012 g b) (w055743 : MvPolynomial.aeval w b ≠ 0)
    (hab : MvPolynomial.aeval w b * u = MvPolynomial.aeval w a) : w913216 g w u :=
  ⟨a, b, ha, hb, w055743, hab⟩

theorem w424041 (hB : w450958) {τ τ' L : Type} [CommRing L] {g : ℕ} (w : τ → L)
    (w' : τ' → L) (f : τ' → τ) (hf : ∀ p, w' p = w (f p)) {u : L} (h : w913216 g w' u) : w913216 g w u := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := h
  have hw : w ∘ f = w' := funext fun p => (hf p).symm
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, (w191102 hB (τ := τ)).2.2.2.2.2.2.2 ha f,
    (w191102 hB (τ := τ)).2.2.2.2.2.2.2 hb f, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename, hw]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, hw]

theorem w326829 (hB : w450958) {τ L : Type} [CommRing L] {g g' : ℕ} (hg : g ≤ g') (w : τ → L)
    {u : L} (h : w913216 g w u) : w913216 g' w u := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := h
  exact ⟨a, b, (w191102 hB (τ := τ)).1 hg ha, (w191102 hB (τ := τ)).1 hg hb, w055743, hab⟩

theorem w915497 (hB : w450958) {τ L : Type} [CommRing L] [Nontrivial L] (w : τ → L)
    (p p' : τ) : w913216 2 w (w p) ∧ w913216 2 w (w p - w p') ∧ w913216 2 w 1 := by
  obtain ⟨hmono, -, hX, h1, hneg, w081924, -, -⟩ := w191102 hB (σ := τ) (τ := τ)
  have h12 : v992012 2 (1 : MvPolynomial τ ℤ) := h1 (by norm_num)
  have w055743 : MvPolynomial.aeval w (1 : MvPolynomial τ ℤ) ≠ 0 := by simp
  refine ⟨⟨MvPolynomial.X p, 1, hmono (by norm_num) (hX p), h12, w055743, by simp⟩,
    ⟨MvPolynomial.X p + -MvPolynomial.X p', 1, w081924 (hX p) (hneg (hX p')), h12, w055743, ?_⟩,
    ⟨1, 1, h12, h12, w055743, by simp⟩⟩
  simp [sub_eq_add_neg]

theorem w347398 (hB : w450958) {k K : Type} [Field k] [Field K] [Algebra k K]
    {𝓑 : v354052 k K} {M : Type} [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M)
    (a₀ a₁ : 𝓑.v185394) {n : ℕ} (Φ : Fin n → K) (w529089 w498774 : 𝓑.v185394 → Fin n) (hs : ∀ b, Φ (w529089 b) = 𝓑.s b)
    (hd : ∀ b, Φ (w498774 b) = 𝓑.D (𝓑.s b)) (ho : o ∉ Set.range j)
    (w557112 : (Matrix.of fun b c => v821038 P (.inr (j c)) b).det ≠ 0)
    (w672845 : ∀ a, ∀ i ∉ Set.range j, w495069 P j a i ≠ 0) :
    w913216 (w241222 (Fintype.card 𝓑.v185394)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
        (Matrix.of fun b c => v821038 P (.inr (j c)) b).det ∧
      (∀ a, ∀ i ∉ Set.range j, w913216 (w241222 (Fintype.card 𝓑.v185394))
        (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) (w495069 P j a i)) ∧
      ∀ i ∉ insert o (Set.range j),
        w913216 (w241222 (Fintype.card 𝓑.v185394)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (v455516 P j o a₀ a₁ i) ∧
        w913216 (w241222 (Fintype.card 𝓑.v185394)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (P.pd (.inr i) (v455516 P j o a₀ a₁ i)) ∧
        w913216 (w241222 (Fintype.card 𝓑.v185394)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2))
          (v739766 P j o a₀ a₁ i) := by
  classical
  set w : M × Fin n → P.L := fun p => P.x (.inr p.1) (Φ p.2) with hw
  obtain ⟨hmono, w579418, hX, h1, hneg, w081924, hmul, -⟩ := w191102 hB (σ := M × Fin n) (τ := M × Fin n)
  set I := Fintype.card 𝓑.v185394 with hI
  let MX : Matrix 𝓑.v185394 𝓑.v185394 (MvPolynomial (M × Fin n) ℤ) :=
    Matrix.of fun b c => MvPolynomial.X (j c, w529089 b)
  set w737117 : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun b c => v821038 P (.inr (j c)) b with w975856
  let f : MvPolynomial (M × Fin n) ℤ →+* P.L := (MvPolynomial.aeval w).toRingHom
  have hfe : ∀ q, MvPolynomial.aeval w q = f q := fun q => rfl
  have hfX : ∀ p, f (MvPolynomial.X p) = w p := fun p => by simp [f]
  have hf : f.mapMatrix MX = w737117 := by
    ext b c
    simp [MX, w737117, hfX, hw, hs, v821038]
  have w140326 : f MX.det = w737117.det := by rw [RingHom.map_det, hf]
  have w026313 : ∀ a b, f (MX.adjugate a b) = w737117.adjugate a b := fun a b => by
    rw [← hf, ← RingHom.map_adjugate]
    rfl
  set D := w737117.det with hD
  have w575570 : IsUnit D := isUnit_iff_ne_zero.2 w557112
  have hdc : ∀ a b, D * w006719 P j a b = w737117.adjugate a b := by
    intro a b
    change D * w737117⁻¹ a b = _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ w575570, one_mul]
  let num : 𝓑.v185394 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, w529089 b)
  let w069530 : 𝓑.v185394 → M → MvPolynomial (M × Fin n) ℤ :=
    fun a i => ∑ b, MX.adjugate a b * MvPolynomial.X (i, w498774 b)
  have hnum : ∀ a i, f (num a i) = D * w495069 P j a i := by
    intro a i
    simp only [num, map_sum, map_mul, w026313, hfX, w495069, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hs, v821038]
  have w737179 : ∀ a, ∀ i ∉ Set.range j, f (w069530 a i) = D * P.pd (.inr i) (w495069 P j a i) := by
    intro a i hi
    rw [w439130.w843312.w448691.w948255.w314573 P j hi]
    simp only [w069530, map_sum, map_mul, w026313, hfX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, hdc]
    simp [hw, hd]
  set A := I * (1 + I) with hA
  have hentry : ∀ b c, v992012 1 (MX b c) := fun b c => hX _
  have w251433 : v992012 A MX.det := by
    have := (hB (M × Fin n) 𝓑.v185394 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 MX hentry
    simpa [hA, hI, add_comm] using this
  have w729375 : ∀ a b, v992012 A (MX.adjugate a b) := by
    intro a b
    rw [Matrix.adjugate_apply]
    have w023342 : ∀ r c, v992012 1 ((MX.updateRow b (Pi.single a 1)) r c) := by
      intro r c
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact h1 le_rfl
        · exact w579418
      · exact hentry r c
    have := (hB (M × Fin n) 𝓑.v185394 1 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ w023342
    simpa [hA, hI, add_comm] using this
  set B := A + 1 + I with w332491
  have w662413 : ∀ (t : 𝓑.v185394 → MvPolynomial (M × Fin n) ℤ), (∀ b, v992012 (A + 1) (t b)) →
      v992012 B (∑ b, t b) := by
    intro t ht
    have := ((hB (M × Fin n) 𝓑.v185394 (A + 1) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ t
      fun b _ => ht b).1
    simpa [w332491, hI] using this
  have w658450 : ∀ a i, v992012 B (num a i) := fun a i => w662413 _ fun b => hmul (w729375 a b) (hX _)
  have w048725 : ∀ a i, v992012 B (w069530 a i) := fun a i => w662413 _ fun b => hmul (w729375 a b) (hX _)
  have w804289 : v992012 B MX.det := hmono (by omega) w251433
  have hQ : 4 * B + 1 ≤ w241222 I := by
    have h3 : 4 * B + 1 ≤ (I + 10) ^ 3 := by
      simp only [w332491, hA]
      ring_nf
      nlinarith [Nat.zero_le I]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have w974735 : ∀ {g : ℕ} {q : MvPolynomial (M × Fin n) ℤ}, g ≤ 4 * B + 1 → v992012 g q →
      v992012 (w241222 I) q := fun hg hq => hmono (hg.trans hQ) hq
  have w458488 : ∀ a, ∀ i ∉ Set.range j, f (num a i) ≠ 0 := fun a i hi => by
    rw [hnum]; exact mul_ne_zero w557112 (w672845 a i hi)
  refine ⟨w512700 w MX.det 1 (w974735 (by omega) w804289) (w974735 (g := 1) (by omega) (h1 le_rfl))
      (by simp) (by simp only [hfe]; rw [w140326, map_one, one_mul]), fun a i hi => ?_, fun i hi => ?_⟩
  · exact w512700 w (num a i) MX.det (w974735 (by omega) (w658450 a i)) (w974735 (by omega) w804289)
      (by rw [hfe, w140326]; exact w557112) (by simp only [hfe]; rw [w140326, hnum])
  have hij : i ∉ Set.range j := fun h => hi (Set.mem_insert_of_mem _ h)
  have w152338 : o ≠ i := fun h => hi (h ▸ Set.mem_insert _ _)
  have w463747 := w672845 a₀ i hij
  have w201569 := w672845 a₁ i hij
  have w420138 := w672845 a₀ o ho
  have w710235 := w672845 a₁ o ho
  have w721173 := w439130.w843312.w448691.w948255.w854328 P j a₀ a₁ hij w152338 w463747 w420138 w710235
  have w808448 : P.pd (.inr i) (v455516 P j o a₀ a₁ i) = v739766 P j o a₀ a₁ i * w495069 P j a₀ i := by
    unfold w387988.w897473.v739766
    rw [div_mul_cancel₀ _ w463747]
  set W := num a₀ i * w069530 a₁ i + -(num a₁ i * w069530 a₀ i) with hW
  have w173605 : v992012 (B + B + 1) W := w081924 (hmul (w658450 _ _) (w048725 _ _)) (hneg (hmul (w658450 _ _) (w048725 _ _)))
  have w716797 : f W = D ^ 2 * (w495069 P j a₀ i * P.pd (.inr i) (w495069 P j a₁ i) -
      w495069 P j a₁ i * P.pd (.inr i) (w495069 P j a₀ i)) := by
    rw [hW, map_add, map_neg, map_mul, map_mul, hnum, hnum, w737179 _ _ hij, w737179 _ _ hij]
    ring
  have w054817 := w458488 a₀ i hij
  have w618747 := w458488 a₁ o ho
  have w079224 := w458488 a₁ i hij
  refine ⟨?_, ?_, ?_⟩
  · refine w512700 w (num a₁ i * num a₀ o) (num a₁ o * num a₀ i)
      (w974735 (by omega) (hmul (w658450 _ _) (w658450 _ _))) (w974735 (by omega) (hmul (w658450 _ _) (w658450 _ _)))
      (by rw [hfe, map_mul]; exact mul_ne_zero w618747 w054817) ?_
    simp only [hfe, map_mul, hnum]
    unfold v455516
    field_simp
  · refine w512700 w (num a₀ o * W) (num a₁ o * (num a₀ i * num a₀ i))
      (w974735 (by omega) (hmul (w658450 _ _) w173605))
      (w974735 (by omega) (hmul (w658450 _ _) (hmul (w658450 _ _) (w658450 _ _))))
      (by rw [hfe, map_mul, map_mul]; exact mul_ne_zero w618747 (mul_ne_zero w054817 w054817)) ?_
    simp only [hfe, map_mul, hnum, w716797]
    rw [w808448, w721173]
    field_simp
  · refine w512700 w (num a₀ o * W * MX.det) (num a₁ o * (num a₀ i * num a₀ i * num a₀ i))
      (w974735 (by omega) (hmul (hmul (w658450 _ _) w173605) w804289))
      (w974735 (by omega) (hmul (w658450 _ _) (hmul (hmul (w658450 _ _) (w658450 _ _)) (w658450 _ _))))
      (by rw [hfe, map_mul, map_mul, map_mul]; exact mul_ne_zero w618747 (mul_ne_zero (mul_ne_zero w054817 w054817) w054817)) ?_
    simp only [hfe, map_mul, hnum, w716797, w140326]
    rw [w721173]
    field_simp


theorem w051990 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w472959 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  change Height.logHeight₁ (0 : F) / _ = 0
  rw [Height.logHeight₁_zero, zero_div]

theorem w505886 {F : Type} [Field F] [NumberField F] : ht (1 : F) = 0 := by
  change Height.logHeight₁ (1 : F) / _ = 0
  rw [Height.logHeight₁_one, zero_div]

theorem w427513 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w051990 _

theorem w667194 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : v566686 F K) : v080867 O (0 : K) = 0 := by
  have h0 : (0 : K) ∈ O.1 := O.1.zero_mem
  unfold v080867
  split_ifs
  have hspec := (O.2.2 0 h0).choose_spec
  set c := (O.2.2 0 h0).choose
  by_contra w713276
  rw [zero_sub, Valuation.map_neg] at hspec
  have h1 : O.1.valuation (algebraMap F K c⁻¹) ≤ 1 := (O.1.valuation_le_one_iff _).2 (O.2.1 c⁻¹)
  have w728137 : O.1.valuation (algebraMap F K c) * O.1.valuation (algebraMap F K c⁻¹) = 1 := by
    rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ w713276, map_one, Valuation.map_one]
  have := mul_le_of_le_one_right' (a := O.1.valuation (algebraMap F K c)) h1
  rw [w728137] at this
  exact absurd (lt_of_le_of_lt this hspec) (lt_irrefl _)

theorem w916908 (hbl : w648276) {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g k : ℕ) :
    (∀ i ≤ 105, ∀ b ≤ g + k, G^[i] b ≤ G^[110] (g + k)) ∧ (∀ i ≤ 105, ∀ b ≤ g, G^[i] b ≤ G^[110] g) ∧
      G^[110] g ≤ G^[110] (g + k) ∧ g + k + 1 ≤ G^[110] g + k ∧ g + k + 1 ≤ G^[110] (g + k) ∧
      10 ^ 6 * 2 ^ g ≤ G^[110] g ∧ 1000 * G^[110] (g + k) ^ 10 ≤ G' (g + k) ∧ 1000 * G^[110] g ^ 10 ≤ G' g := by
  obtain ⟨w926297, hJ'⟩ := w513829
  obtain ⟨hlt, -, -, hmono, w252694, w004267, -, -, w723954, -, -⟩ := hbl G w926297
  have w313712 : ∀ b, G b ≤ G^[110] b := fun b => by
    simpa using hmono 1 110 b b (by norm_num) le_rfl
  have key : ∀ b, 1000 * G^[110] b ^ 10 ≤ G' b := fun b => by
    set T := G^[110] b with hT
    have h2 : T * T ≤ G^[111] b := (w252694 110 b _ _ le_rfl le_rfl).2.1
    have h4 : T * T * (T * T) ≤ G^[112] b := (w252694 111 b _ _ h2 h2).2.1
    have h2' : T * T ≤ G^[112] b := h2.trans (hmono 111 112 b b (by norm_num) le_rfl)
    have w376869 : T * T * (T * T) * (T * T * (T * T)) ≤ G^[113] b := (w252694 112 b _ _ h4 h4).2.1
    have w155332 : T * T ≤ G^[113] b := h2'.trans (hmono 112 113 b b (by norm_num) le_rfl)
    have w754179 : T * T * (T * T) * (T * T * (T * T)) * (T * T) ≤ G^[114] b :=
      (w252694 113 b _ _ w376869 w155332).2.1
    have hk : 1000 ≤ G^[114] b :=
      le_trans (by norm_num) ((w004267 b).trans (hmono 3 114 b b (by norm_num) le_rfl))
    have h5 : 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) ≤ G^[115] b :=
      (w252694 114 b _ _ hk w754179).2.1
    have w911673 : G^[115] b ≤ G^[99 ^ 2] b := hmono 115 (99 ^ 2) b b (by norm_num) le_rfl
    have h7 : w126701 G b ≤ G' b := by simpa using hJ' b
    calc 1000 * T ^ 10 = 1000 * (T * T * (T * T) * (T * T * (T * T)) * (T * T)) := by ring
      _ ≤ G' b := h5.trans (w911673.trans ((w723954 2 (by norm_num) b).trans h7))
  refine ⟨fun i hi b hb => hmono i 110 b (g + k) (by omega) hb,
    fun i hi b hb => hmono i 110 b g (by omega) hb,
    hmono 110 110 g (g + k) le_rfl (by omega), ?_, ?_, ?_, key _, key _⟩
  · have := (hlt g).trans_le (w313712 g)
    omega
  · have := (hlt (g + k)).trans_le (w313712 (g + k))
    omega
  · have h2g : 2 ^ g ≤ G^[1] g := (w252694 0 g g g le_rfl le_rfl).2.2.2.1
    have w801017 : 2 ^ g ≤ G^[3] g := h2g.trans (hmono 1 3 g g (by norm_num) le_rfl)
    have w911673 : 10 ^ 6 ≤ G^[3] g := le_trans (by norm_num) (w004267 g)
    exact ((w252694 3 g _ _ w911673 w801017).2.1).trans (hmono 4 110 g g (by norm_num) le_rfl)

theorem w645148 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ}
    {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w539986, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w539986 i j).trans hH,
    fun j => (hBc j).trans hH, he⟩

theorem w465574 {G : ℕ → ℕ} (hrep : w592678 G) {F K : Type} [Field F] [NumberField F] [Field K]
    [Algebra F K] {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g g' : ℕ} {H₀ H' : ℝ} (w240261 : v686540 𝓑 P₀ y g H₀)
    (hg : g ≤ g') (hH : H₀ ≤ H') {f : K} (hf : v208099 F 𝓑.t y g' H' f) :
    v208099 F 𝓑.t y (G g') (G g' * (1 + H')) (𝓑.D f) ∧ ∃ B : Set (v566686 F K), B.encard ≤ G g' ∧
      ∀ O ∉ B, ht (v080867 O f) ≤ G g' * (1 + H' + ht (v080867 O 𝓑.t) + ht (v080867 O y)) := by
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g' H' w240261.model 𝓑.w308399
    ⟨w240261.degree.1.trans hg, fun i => (w240261.degree.2 i).trans hg⟩ (w240261.height_le.trans hH)
  obtain ⟨w252694, w579418, -⟩ := hab f f hf hf
  refine ⟨w252694 _ (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
  by_cases w029106 : f = 0
  · refine ⟨∅, by simp, fun O _ => ?_⟩
    rw [w029106, w667194 O, w472959]
    have w837062 : 0 ≤ H' := (w427513 P₀).trans (w240261.height_le.trans hH)
    have := w051990 (v080867 O 𝓑.t)
    have := w051990 (v080867 O y)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · refine ⟨_, w579418 w029106, fun O hO => ?_⟩
    simp only [Set.mem_ofPred_eq, not_or, not_lt] at hO
    exact hO.2

theorem w749129 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g : ℕ}
    {H₀ : ℝ} (w004413 : 0 ≤ H₀) {j : ℕ} (hj : j ≤ g) : v208099 F t y g H₀ (t ^ j) := by
  refine ⟨Polynomial.C (Polynomial.X ^ j), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp,
    fun i l => ?_,
    fun l => ?_, by rw [Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    · simpa using hj
    · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]
      split_ifs
      · rw [w505886]; exact w004413
      · rw [w472959]; exact w004413
    · rw [Polynomial.coeff_zero, w472959]; exact w004413
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [w505886]; exact w004413
    · rw [w472959]; exact w004413

theorem w408944 {G : ℕ → ℕ} (hrep : w592678 G) (hG : ∀ b, b < G b) {F K : Type} [Field F]
    [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ : ℝ}
    (w240261 : v686540 𝓑 P₀ y g H₀) (hg : 2 ≤ g) :
    v208099 F 𝓑.t y g H₀ 𝓑.t ∧ ∀ a, v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) ∧
      v208099 F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s a)) := by
  have w004413 : 0 ≤ H₀ := (w427513 P₀).trans w240261.height_le
  have w048693 : g ≤ G g := (hG g).le
  refine ⟨by simpa using w749129 (t := 𝓑.t) (y := y) (F := F) w004413 (j := 1) (by omega),
    fun a => ?_⟩
  obtain ⟨-, hab⟩ := hrep F K P₀ 𝓑.t y 𝓑.D g H₀ w240261.model 𝓑.w308399 w240261.degree w240261.height_le
  have hj : (a.2 : ℕ) ≤ g := by
    have h1 := a.2.isLt
    have h2 := w240261.w119525 a.1
    omega
  have hs : v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s a) :=
    (hab _ _ (w749129 w004413 hj) (w240261.basis a.1).2).1 _ (Or.inr (Or.inl rfl))
  refine ⟨hs, ?_⟩
  have w417284 : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hG g; omega)
  have w014067 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  obtain ⟨-, hab'⟩ := hrep F K P₀ 𝓑.t y 𝓑.D (G g) (G g * (1 + H₀)) w240261.model 𝓑.w308399
    ⟨w240261.degree.1.trans w048693, fun i => (w240261.degree.2 i).trans w048693⟩ (w240261.height_le.trans w014067)
  exact (hab' _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))

open Height in
theorem w112910 {E : Type} [Field E] [NumberField E] (x y : E) :
    ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have w731930 : ((totalWeight E : ℕ) : ℝ) = finrank ℚ E := by
    exact_mod_cast totalWeight_eq_finrank E
  have h := logHeight₁_add_le x y
  rw [w731930] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

theorem w455583 {E : Type} [Field E] [NumberField E] (c : ℕ) : ht (c : E) ≤ c := by
  induction c with
  | zero => rw [Nat.cast_zero, w472959, Nat.cast_zero]
  | succ c ih =>
    have h := w112910 (c : E) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    rw [w505886] at h
    push_cast
    linarith

theorem w650298 {X Y T H₀ H : ℝ} (hX : 0 ≤ X) (w029736 : X ≤ T) (hY : 0 ≤ Y) (w492727 : Y ≤ T)
    (w004413 : 0 ≤ H₀) (w803135 : H₀ ≤ H) : X * (1 + Y * (1 + H₀)) ≤ T * (1 + T * (1 + H)) := by
  have h1 : Y * (1 + H₀) ≤ T * (1 + H) := mul_le_mul w492727 (by linarith) (by linarith) (hY.trans w492727)
  have h2 : 0 ≤ Y * (1 + H₀) := mul_nonneg hY (by linarith)
  exact mul_le_mul w029736 (by linarith) (by linarith) (hX.trans w029736)

theorem w741004 {X T H₀ H : ℝ} (hX : 0 ≤ X) (w029736 : X ≤ T) (hT : 1 ≤ T) (w004413 : 0 ≤ H₀)
    (w803135 : H₀ ≤ H) : X * (1 + H₀) ≤ T * (1 + T * (1 + H)) := by
  refine le_trans ?_ (w650298 hX w029736 zero_le_one hT w004413 w803135)
  nlinarith

theorem w105814 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {a T G' : ℕ} {b H : ℝ} (h : v208099 F t y a b f) (ha : a ≤ T) (hb : b ≤ T * (1 + T * (1 + H)))
    (hT : 2 * T ^ 2 ≤ G') (hH : 0 ≤ H) : v208099 F t y G' (G' * (1 + H)) f := by
  have w414016 : T ≤ T ^ 2 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0]
    · exact Nat.le_self_pow (by norm_num) T
  refine w645148 h (by omega) (hb.trans ?_)
  have h1 : (T : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast w414016
  have h2 : 2 * (T : ℝ) ^ 2 ≤ G' := by exact_mod_cast hT
  have h3 : 0 ≤ (T : ℝ) ^ 2 * H := by positivity
  have h4 : 2 * (T : ℝ) ^ 2 * (1 + H) ≤ G' * (1 + H) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

end w387988.w897473.w785108
