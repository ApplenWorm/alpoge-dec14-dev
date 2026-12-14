module
public import P.M43053
public import P.M11848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217 w439130.v896959

namespace w368396

theorem w776353 {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : v023688 x ≤ v023688 a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem w861476 {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : v023688 a ≤ B) (h₂ : v023688 b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (w796135 b).trans h₂
  have key : ∀ x : ℤ, v023688 x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (w796135 b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((w776353 ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((w776353 hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w275051 (x : ℤ) (a : ℕ) : v023688 (x ^ a) ≤ a * v023688 x := by
  induction a with
  | zero => simp [v023688]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [w291279 (x ^ a) x]

theorem w247589 {x : ℤ} (h : 0 < x) : v023688 x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [v023688, abs_of_pos (by linarith), max_eq_right this]

theorem w702192 {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem w338128 {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : w351462 f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem w257533 (T : Finset φ) : w351462 (v454453 σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((w642993 _).mul (w478192 _ fun f _ => w642993 _)).mul (w478192 _ fun f _ => w642993 _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem w121264 (hS : w851483) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (w513829 : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : v665907 k (3 * Q) J (hom k D))
    (hb : ∀ f w, v665907 k (3 * Q) J (hom k (b f w))) :
    v665907 k' Q J (w931249 k D bi) ∧ ∀ l, v665907 k' Q J (w800194 k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (v810589 σ ν φ) ℤ} {e e' : ℕ},
      v665907 k (3 * Q) J F → w351462 g e → w351462 g' e' → k + e ≤ k' → k + e' ≤ k' →
      v665907 k' Q J (rename .inl F * g) ∧ v665907 k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he w681963
    obtain ⟨x, rfl, hx⟩ := w338128 hg
    obtain ⟨y, rfl, hy⟩ := w338128 hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective w513829 hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (v810589 σ ν φ) ℤ} {e : ℕ},
      v665907 k (3 * Q) J F → w351462 g e → k + e ≤ k' → v665907 k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have w181406 : ∀ f, w351462 (o097893 bi σ f) 1 := fun f => w642993 _
  refine ⟨one hD ((w181406 none).mul (w257533 _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((w642993 _).mul (w181406 none)).mul (w257533 _)) (by omega)
  · rw [w800194]
    split_ifs
    · exact one hD ((w257533 _).mul (((w642993 _).mul (w181406 _)).mul ((w642993 _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((w257533 _).mul (w181406 none)) ((w257533 _).mul ((w181406 none).mul
        (((w642993 _).mul (w642993 _)).mul ((w642993 _).pow a)))) (by omega) (by omega)).2

theorem w145039 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : w007973 K n (α ⊕ β)} (h : v734020 p K n den num e u k P) (hk : k ≤ k') :
    v734020 p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : w007973 K n ι}, A ∈ w271546 p _ K 1 k → A ∈ w271546 p _ K 1 k' := fun hA =>
    w606670.2 fun a ha => (w606670.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, w911673⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, w911673⟩

theorem w555293 (n k k' w205606 w351312 w187785 w162877 : ℕ) :
    (w205606 + w351312) * k + (n * k + 1) * (w187785 * ((w205606 + w351312) * k * k + 2)) + 1 ≤ w492142 n k k' w205606 w351312 w187785 w162877 ∧
    k' + 2 * k + 2 * w162877 + n * k + 5 ≤ w492142 n k k' w205606 w351312 w187785 w162877 := by
  rw [w492142]
  generalize w205606 + w351312 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (w187785 * (c * k * k + 2)) ≤ (a + 2) * ((w187785 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((w187785 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos w187785)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (w187785 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((w187785 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end w368396
open w368396

theorem w904469 : w270373 := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' w132921 κ m w546469 w762839 _ hk hI hM w433931 J t D b bi cls M w513829 ht w563522 w582664 hD w521748
    hint hinf w169087 M0 w878357 hpr
  obtain ⟨n1, w570428⟩ := w555293 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans w433931)
  replace w570428 := w570428.trans w433931
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 w513829
  have w630743 : k * (Fintype.card (σ ⊕ ν) + 1) ≤ w132921 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have w597286 : ∀ x : ℕ, x ≤ w546469 + w132921 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * w762839 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans w513829
  have w585370 : 1 ≤ J := by exact_mod_cast w597286 1 (by omega)
  have w153466 := w597286 _ (show 3 * w762839 ≤ _ by omega)
  have w710860 := w597286 _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have w847787 : 0 < J := by linarith
  have w450000 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * w762839 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at w563522 w582664 hinf
  have w413276 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have w373745 : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, v665907 k Q J F → Q' ≤ Q → v665907 k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [v023688] using w847787.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (w796135 _)).trans (hF.2 c)
  obtain ⟨N, x, w314287, hx, w900349, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, w077341, w856154⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at w900349 lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 w153466 w710860
  rw [hcd] at n1 w710860
  have w018519 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 w314287.ne'
  have w178811 : ∀ o, v023688 (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [w077341 ▸ w900349, w856154 l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, v665907 k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ v023688 (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [w702192, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [w077341, w856154, hx], w077341]
    · have h1 := w373745 (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 w847787.le (by positivity) (fun a => by simpa using h1.2 a) w178811
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have w109557 : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val w563522).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ w018519) hD this.symm
  have w348245 : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val w563522).1, (val (w582664 f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ w018519)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [w348245]; exact w861476 w109557 (val (w582664 f w)).2 (val w563522).2) (by positivity)
  have w512847 : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 w109557
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, w348245]
    field_simp
  have w698452 : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero w018519 (w521748 f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, w073250, w464261⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (w698452 none)
    (fun f => ⟨mul_ne_zero (w698452 _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have w641148 := mul_le_mul_of_nonneg_right n1 w847787.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have w042049 : 0 ≤ n * k * (s * J) := by positivity
  have w320867 : ∀ f, v023688 (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (w275051 _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, v023688 (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ w132921 * J := fun f => by
    linarith [w291279 (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), w320867 none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = v023688 (d none) / J + 1 / Q := ⟨_, rfl⟩
  have w737277 : t₀ * J = v023688 (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := w796135 (d none); rw [ht₀]; positivity
  have w755196 : J / Q ≤ J := div_le_self w847787.le w413276
  have w830956 : 0 ≤ J / Q := by positivity
  have w420966 : t₀ ≤ w132921 := le_of_mul_le_mul_right (by linarith [ld none]) w847787
  have w666225 : ∀ w, v023688 (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : v023688 (y none w) ≤ v023688 (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [v023688, v023688, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, v023688 v ≤ w132921 * J → v023688 v ≤ w132921 * J ∧ (0 : ℝ) ≤ w132921 ∧ (w132921 : ℝ) ≤ w132921 :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, w617143, w020316, w209388, w574720, w251368⟩ : ∃ z : v810589 σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun w617143
  have em : ∀ T, eval z (v454453 σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [v454453, map_mul, map_prod, eval_X, z0, w020316, w209388, w077341]
  have en : ∀ f, eval z (o097893 bi σ f) = x (.inr (bi f)) := fun f => by rw [o097893, eval_X, z0, w856154]
  have w121947 : eval z (w931249 k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [w931249, map_mul, map_mul, eval_rename, w617143, en, em]
  obtain ⟨w461595, w298049⟩ := w121264 hS (a := n * k) (k' := w132921) bi w153466 (by omega) (w373745 w563522 (by omega))
    fun f w => w373745 (w582664 f w) (by omega)
  obtain ⟨H, H0, w391041, w357067, w891873⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (w931249 k D bi) (w800194 k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => w132921) (Sum.elim (fun f => f.elim t₀ fun _ => w132921) fun _ => w132921))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => w132921) fun _ => w132921)) (t₀ * (n * k : ℕ)) M (w597286 _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [w178811 o])
      · exact ⟨show v023688 (z (.inr (.inl none))) ≤ t₀ * J by rw [w020316]; linarith, t0, w420966⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [w020316]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact w209388 f ▸ h1.trans (la f)
        · rw [w574720]
          linarith [lx (.inr (bi none))]
        · exact w251368 f ▸ h3.trans (la f)
      · exact ⟨w666225 w, t0, w420966⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), w320867 (some f)]))
    w461595 w298049
    (by
      rw [Sum.elim_comp_inl, w121947]
      exact mul_ne_zero w109557 (mul_ne_zero (w698452 _) (mul_ne_zero (mul_ne_zero w314287.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, w121947]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [w800194, map_mul, map_mul, map_mul, eval_rename, w617143, en, em, eval_X, w020316]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * w512847 f w
      · rw [w800194, map_mul, map_mul, eval_rename, w617143, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, w574720, w020316]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, w251368,
            w574720, w020316]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from w209388 f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from w209388 f ▸ w209388 f' ▸ w073250 h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have w726233 : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => w521748 _) (div_ne_zero (pow_ne_zero _ dq) (w521748 _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := w521748 none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * v023688 (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos w726233 _).ne' (Rat.cast_ne_zero.2 (w521748 _)), Real.log_pow, w247589 (d0 none), Nat.cast_mul]
      simp only [h2] at w464261
      rw [h1, h3] at w464261
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) w762839]
      have h5 : 1 / (w132921 : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ w132921 by omega))
      have w911673 := mul_le_mul_of_nonneg_right (add_le_add h4 h5) w847787.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have w376869 : (t₀ * (n * k : ℕ) + 1 / w132921) * J = n * k * v023688 (d none) + ((n : ℝ) * k / Q + 1 / w132921) * J := by
        rw [add_mul, mul_right_comm, w737277]
        push_cast
        ring
      simp only [Sum.elim_inl, w209388]
      rw [← Finset.sum_div, le_div_iff₀ w847787, w376869]
      linarith)
    M0 (w878357.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) w847787.le))
    (fun p _ hp w729626 => by
      obtain ⟨Q₀, R, q0, w087246, w105579⟩ := hpr p (by omega) w729626
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R w563522.1 (fun f w => (w582664 f w).1) q0 w087246 w105579
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, w145039 h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J w847787.le H0 w391041 w357067 ?_ (fun l => ?_) w891873
  · show z (.inl none) ≠ 0
    rw [z0, w077341]
    exact w314287.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, w077341, w856154, hx]

end w439130.w966260.w249689
