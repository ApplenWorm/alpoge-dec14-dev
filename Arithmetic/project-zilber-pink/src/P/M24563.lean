import P.M27053
import P.M33995
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {g : ℕ} {σ : ℂ ≃+* ℂ}

def w922840 : Prop := ∀ g, w143928 fun L => ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
  σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ w499241 g, ∃ τ' ∈ w499241 g, ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ y : w613553 g → ℤ, σ (w456816 τ fun i => (y i : ℚ) / L) =
      κ * w456816 τ' fun i => ((((fromBlocks (k • 1) 0 0 1 : v460876 g ℤ) *ᵥ y) i : ℤ) : ℚ) / L

theorem w493394 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  have := w137244 h e
  convert this using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem w288762 (a b : ℤ) : v201174 g a * v201174 g b = v201174 g (a * b) := by simp [v201174, fromBlocks_multiply, smul_smul, -zsmul_eq_mul, mul_comm]
theorem w687887 {N : ℕ} {a b : ℤ} (h : (a : ZMod N) = b) : w217210 N (v201174 g a) (v201174 g b) := by
  have : w687699 N (a • (1 : Matrix (Fin g) (Fin g) ℤ)) = w687699 N (b • 1) := by rw [w105036, w105036, h]
  rw [w545402]; ext (i | i) (j | j)
  exacts [congrFun (congrFun this i) j, rfl, rfl, rfl]
theorem w506992 (k : ℤ) : (v201174 g k)ᵀ * J (Fin g) ℤ * v201174 g k = k • J (Fin g) ℤ := by
  simp [v201174, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, -zsmul_eq_mul]
theorem w913521 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : w217210 N (v201174 g k * v201174 g k') 1 := by
  rw [w288762, ← w647321]
  have := w137244 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  exact w687887 (w873483 hN (by push_cast; rw [this, mul_comm (k : ℂ), mul_div_assoc]))
theorem w453581 (τ : w300491 g) (y : w613553 g → ℂ) : w864701 τ (-y) = w864701 τ y := by
  rw [w864701, w864701, ← (Equiv.neg _).tsum_eq]
  congr 1; ext n
  have e1 : (-y) ∘ .inl = -(y ∘ Sum.inl) := rfl
  have e2 : (-y) ∘ .inr = -(y ∘ Sum.inr) := rfl
  simp only [term, Equiv.neg_apply, e1, e2, map_neg, ← neg_sub', mulVec_neg, neg_dotProduct_neg]
theorem w243383 (M : ℕ) (τ : w300491 g) (c : w529675 g M) : w814753 M τ c = w864701 τ ((M : ℂ)⁻¹ • w684624 fun i => (c i : ℕ)) := by
  rw [← w447723, w814753]; simp
theorem w308752 {M : ℕ} (hM : 0 < M) (m : w613553 g → ℤ) : (M : ℂ) • (M : ℂ)⁻¹ • w684624 m ∈ w091238 (w613553 g) := by
  rw [smul_inv_smul₀ (by exact_mod_cast hM.ne')]; exact w854902 m

theorem w385537 (l1 : v804937) (w079641 : v972529) (hB : w006228) (hC : w922840) : w496287 := by
  intro g
  obtain ⟨M₁, p₁, hB⟩ := hB g 1 one_pos
  obtain ⟨M₂, p₂, hC⟩ := hC g
  refine ⟨M₁ * M₂, by positivity, fun M hM hd σ τ hτ => ?_⟩
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have w257914 : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have w312087 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (w257914 h) 2)
  have w831488 : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => w405044 σ (hL2 n)
  have : ∀ n, ∃ t ∈ w499241 g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) →
      σ (w864701 τ y) = s * w864701 t (w871141 (v201174 g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [w447723, w447723, ← w313727, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs w573381 using this
  have : ∀ n, ∃ δ : v460876 g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ w217210 (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, w864701 (t (n + 1)) y = κ * w864701 (t n) (w871141 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := w405044 σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ w091238 (w613553 g) → σ (w864701 τ (w871141 (v201174 g k') *ᵥ z)) = s m * w864701 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (w913521 (hL2 n) (w493394 (hL2 m) (w312087 hm) (hk m)) hk').w507286 dvd_rfl hz
        rw [w573381 m _ (w866382 _ (w449390 (w257914 hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (w335355 l1 (ht m)).w443008 hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, w243383, w243383, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (w308752 (hL n) _), a (n + 1) n.le_succ _ (w308752 (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := w367788 l1 w079641 γ (ht (n + 1)) (w086589 l1 (B.w602365 γ hγ))
    rw [← e] at h
    have w217862 := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.w602365 γ hγ with c | c
    · exact ⟨γ.1, w217862, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using w217862, w545402.2 (by rw [map_neg, w545402.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, w453581, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → v460876 g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have w047994 : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, w864701 (t n) y = c * w864701 (t 0) (w871141 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → v460876 g ℤ := fun n => P n * v201174 g (k n)
  have v1 : ∀ a b, a ≤ b → w217210 (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : w687699 (2 * Lv a) (P a) = w687699 (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, w545402.1 ((d2 b).v873494 (Nat.mul_dvd_mul_left 2 (w257914 h))), map_one, mul_one]
    have h2 := (w687887 (g := g) (w873483 (hL2 a) ((hk a).symm.trans (w493394 (hL2 b) (w312087 h) (hk b))))).v873494 (w831488 a)
    rw [w545402, map_mul, map_mul, h1, w545402.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) → σ (w864701 τ y) = s 0 * w864701 (t 0) (w871141 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := w047994 n
    have a : ∀ y, (Lv n : ℂ) • y ∈ w091238 (w613553 g) → σ (w864701 τ y) = s n * c * w864701 (t 0) (w871141 (v n) *ᵥ y) := fun y hy => by
      rw [w573381 n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.w344779 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [w243383, ← map_ne_zero σ] at h0
    have hy := w308752 hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).w507286 (N := M) (by simp [Lv]) hy
    have a1 := w573381 0 _ (w449390 (hML 0) hy)
    have a2 := a _ (w449390 (hML n) hy)
    rw [← one_mul (v201174 g (k 0)), ← P0, e, (w335355 l1 (ht 0)).w443008 (w866382 _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let w899098 : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have w674330 : ∀ N, 0 < N → N ∣ 2 * Lv (w899098 N) := fun N hN => by
    simp only [w899098]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (w899098 N), w353593.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (w899098 N),
    w493394 (hL2 _) ((w674330 N hN).trans (w831488 _)) (hk _), w545402.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (w449390 ?_ hy)⟩, k 0, by simp [w899098, v, P0, v201174], ?_⟩
  · rcases le_total (w899098 N) (w899098 N') with h | h
    · exact (v1 _ _ h).v873494 (w674330 N (Nat.pos_of_dvd_of_pos b a))
    · exact w545402.2 (w545402.1 ((v1 _ _ h).v873494 (b.trans (w674330 N' a)))).symm
  · calc _ = (v201174 g (k (w899098 N)))ᵀ * ((P (w899098 N))ᵀ * J (Fin g) ℤ * P (w899098 N)) * v201174 g (k (w899098 N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(w047994 _).1, w506992]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (w674330 N' a)))
  · have := w493394 (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (w831488 0)) (hk 0)
    exact_mod_cast this

theorem w544902 (l1 : v804937) (w079641 : v972529) (h1 : w496287) (τ τ' : w300491 g) (u : ℕ → v460876 g ℤ) (h : w180751 σ τ τ' u) (N : ℕ) (hN : 0 < N)
    (τ₁ : w300491 g) (hτ₁ : τ₁ ∈ w499241 g) : ∃ τ₁' u₁, w180751 σ τ₁ τ₁' u₁ ∧ w217070 N (u₁ N) (u N) := by
  obtain ⟨M₀, h0, h1⟩ := h1 g
  have hM : 0 < M₀ * N := by positivity
  have hM2 : 0 < 2 * (M₀ * N) ^ 2 := by positivity
  have hd : N ∣ 2 * (M₀ * N) ^ 2 := ((Dvd.intro_left _ rfl).trans (dvd_pow_self _ two_ne_zero)).mul_left _
  obtain ⟨s, v, m, k, e, hk⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ h.src
  obtain ⟨s₁, v₁, m₁, k₁, e₁, hk₁⟩ := h1 _ hM (Dvd.intro _ rfl) σ τ₁ hτ₁
  obtain ⟨B, w747348, w583709, w462446⟩ := v233583 (w335355 l1 h.src) (w335355 l1 h.src) (w335355 l1 m.tgt) (w335355 l1 h.tgt)
    (w353593.1 m).2.2 (w353593.1 h).2.2 (A := 1) one_pos (by simp) (by simp)
  replace w747348 : Bᵀ * J (Fin g) ℤ * B = J (Fin g) ℤ := by simpa using w747348
  obtain ⟨w, w383109, hw⟩ := (w353593.1 m).2.2.v308409 (w335355 l1 m.tgt)
  obtain ⟨κ, -, hκ⟩ := (w383109.trans (w353593.1 h).2.2).val
  have hχ := w014184 (w335355 l1 m.tgt) (w335355 l1 h.tgt) w747348 (κ := κ) (by
    rintro y ⟨n, hn, hy⟩
    have c : 0 < 2 * n ^ 2 := by positivity
    have : w217210 (2 * n ^ 2) (u (2 * n ^ 2) * w (2 * n ^ 2)) B := w545402.2 (by
      rw [map_mul, ← mul_one (u _), w545402.1 (w583709 _ c), map_mul, mul_assoc, (hw _ c).2, mul_one])
    obtain ⟨z, hz, w337609⟩ := this.w507286 dvd_rfl hy
    have := hκ n _ c dvd_rfl y hy
    rw [w337609, (w335355 l1 h.tgt).w443008 (w866382 _ hy) hz] at this
    simpa using this)
  refine ⟨_, _, (w149037 l1 w079641 g).1 _ _ _ _ _ _ _ m₁ (w158508 l1 w079641 ⟨B, SymplecticGroup.mem_iff'.2 w747348⟩ m₁.tgt hχ),
    w545402.2 ?_⟩
  have a := (w687887 (g := g) (w873483 hM2 (a := k₁) (b := k) (by exact_mod_cast hk₁.symm.trans hk))).v873494 hd
  rw [← mul_one (u N), w545402.1 (w583709 N hN), map_mul, map_mul, w545402.1 (m.w555095 N _ hM2 hd), w545402.1 (m₁.w555095 N _ hM2 hd),
    e, e₁]
  exact congrArg _ (w545402.1 a)

theorem w919560 (τ : w300491 g) (y : w613553 g → ℚ) (m : w613553 g → ℤ) : w456816 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * w456816 τ y := by
  have : (fun i => ((y i + m i : ℚ) : ℂ)) = (fun i => (y i : ℂ)) + w684624 m := by ext i; simp [w252276]
  rw [w416130, w416130, this, w177974, w344779, ← w958366, w825177]
  congr 2
  simp only [dotProduct, w252276, Function.comp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (y _ : ℂ)]
  ring
theorem w863974 (M M' : ℕ) (h : 0 < M') (hd : M ∣ M') :
    (w500648 M : Set (w300491 g → ℂ)) ⊆ w500648 M' ∧ w006465 g M' ≤ w006465 g M := by
  obtain ⟨e, rfl⟩ := hd
  have he := Nat.pos_of_mul_pos_left h
  let φ : w529675 g M → w529675 g (M * e) := fun c i => ⟨c i * e, Nat.mul_lt_mul_of_pos_right (c i).2 he⟩
  have hφ : ∀ τ, w814753 (M * e) τ ∘ φ = w814753 M τ := fun τ => by
    ext c; simp only [w814753, Function.comp, φ]; congr 1; ext i
    push_cast; exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')
  refine ⟨?_, Subgroup.closure_mono fun γ hγ τ hτ => ?_⟩
  · rintro f ⟨k, P, hP, -, rfl⟩
    exact ⟨k, MvPolynomial.rename φ P, hP.rename_isHomogeneous, fun _ => trivial, by
      simp only [MvPolynomial.eval_rename, hφ]⟩
  · obtain ⟨s, hs, h⟩ := hγ τ hτ
    exact ⟨s, hs, by rw [← hφ, ← hφ, h]; rfl⟩

end w810138.w994896
