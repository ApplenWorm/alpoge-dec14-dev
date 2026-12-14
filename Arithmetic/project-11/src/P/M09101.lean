import P.M78262
import P.M37323
import P.M78089

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201)

section w568436
variable {n : ℕ} {q : ℕ → ℕ}

private theorem w076045 {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (w713276 : q ≠ q') : v558972 q l ≠ v558972 q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [v558972] at this
  omega

private def w063380 (hq : ∀ i, 2 ≤ q i) (w713276 : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) : v887503 n q where
  idx := idx
  box i := Classical.choose (w060629 (hq i) (hq (i + 1)) (w076045 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (w713276 i i.2)))
  w076362 i := Classical.choose_spec (w060629 (hq i) (hq (i + 1)) (w076045 (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (w713276 i i.2)))

private theorem w385884 (hq : ∀ i, 2 ≤ q i) (w713276 : ∀ i < n, q i ≠ q (i + 1)) (c : v887503 n q) (I : Finset v642603) :
    ∃ c' : v887503 n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := w112164 (q n) I
  refine ⟨w063380 hq w713276 fun i => if i < n then c.idx i else l, fun i hi => by simp [w063380, hi], ?_⟩
  simpa [v887503.name, w063380] using hl

private theorem w077078 {c : v887503 n q} {I : Finset v642603} (h : ∀ i < n, c.name i ∈ I) :
    w704569 (fun ω (i : Fin n) => c.X i ω) (w886509 I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [v887503.X, v724479, v887503.name] at this ⊢
  rw [this]
end w568436

section w075883
variable [v080436] {A : v746865} {d : v622112 A} {n a : ℕ} {s : Sc} {𝒮 : w439130.w181769.w889322 A n 10 s} {T : w302649 a 𝒮}
  {c c' : v887503 n (size n s)} {I : Finset v642603} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem w786642 (h : v750023 d T c I u uo R B ς e δ) {R' B' w424522 e' δ' : ℝ} (hR : R ≤ R') (hB : B ≤ B')
    (w772462 : ς ≤ w424522) (he : e ≤ e') (hδ : δ ≤ δ') : v750023 d T c I u uo R' B' w424522 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono w772462 fun _ hp => ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem w985891 (h : v750023 d T c I u uo R B ς e δ) (hc : ∀ i < n, c'.idx i = c.idx i) :
    v750023 d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [v887503.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + w398963 _ (w136914 (c'.X i)) ω) = fun ω i => E ω i + w398963 _ (w136914 (c.X i)) ω := by
      funext ω i
      simp only [v887503.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def w038715 (d : v622112 A) (T : w302649 a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : v887503 n (size n s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    v750023 d T c I u uo (s.lam * v594492 s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.w109547 3) (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ w225675 u ^ 2 + k * (v918804 n a s ^ 2 / 2) ≤ (s.lam * v594492 s / 10) ^ 2
end w075883

private theorem w140324 {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (w316566 : ε ≤ 1) (w911673 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (w532320 : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤ ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have w846707 : 0 < t := by linarith
  have w046116 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos w846707 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have w007199 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have w239942 : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := w911673.trans hε2
  have w404545 : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have w733471 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have w794563 : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos w846707 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have w171090 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have w040100 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos w846707 4]
  · rw [le_div_iff₀ w846707]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos w846707 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos w846707 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn w171090 (by linarith) w846707.le
    have w038255 : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have w591485 : 1 ≤ l := by nlinarith
    have w326185 : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem v478784 {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem w486195 (w352537 : w826989) (w549977 : w794693) (w694053 : w204106)
    (w467914 : w282232) : w436789 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, w911673, -, -, -, w240261, w463900⟩ := w549977 hadm
  have hT : (10 : ℝ) ^ 6 ≤ v594492 s := (w439130.w181769.w056155 le_rfl).trans hadm.ok.1
  have w846707 : 0 < v594492 s := by linarith
  have hl : v594492 s ≤ s.lam := by simpa using hadm.ok.w358736 (a := 1) (by have := K.w713525; omega)
  have w513829 : s.lam ^ 5 ≤ s.J := hadm.ok.w008682 (by have := K.w093699; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans w513829
  have w340901 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < v874003 n a s := pow_pos (inv_pos.2 w846707) _
  have w316566 : v874003 n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 w846707.le) (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ v594492 s := (w439130.w181769.w293353 (n : ℝ)).trans hadm.ok.1
  have hti : s.w109547 3 = s.lam⁻¹ ^ 3 := rfl
  have w240723 : v918804 n a s = v874003 n a s * s.lam / v594492 s := rfl
  have hnum := fun k hk => w140324 (by linarith) hε0 w316566 w911673 hn1 hnt (Nat.cast_nonneg k) hk
  have w423175 : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.v929462 n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := w423175 i; omega⟩
  have w866331 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.v115716 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.v115716 n 10 (3 * n + 51 - i)
    rw [e]
    exact w240261 _
  have w424931 : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := w866331 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have w713276 : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := w866331 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast w423175 (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.v115716 n 10) := monotone_nat_of_le_succ fun k => by
      have := w240261 k
      have : (s.v115716 n 10 k : ℝ) ≤ s.v115716 n 10 (k + 1) := by nlinarith [(Nat.cast_nonneg (s.v115716 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := w385884 w423175 w713276 (w063380 w423175 w713276 fun _ => 0) ∅
  obtain ⟨c₁, hc₁, w340821⟩ := w385884 w423175 w713276 c₀ (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [v887503.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have w512847 : Loc Z := (w063112.w977788 I₁).w966344 (w077078 mem₁)
  have hH : H Z ≤ v594492 s ^ 2 / 400 := by
    refine (w075803.w110713.w093035 w512847).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i) (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤ Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ v594492 s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, w000881⟩ := w439130.w181769.w082794 hd 1 (by have := K.w093699; omega)
  obtain ⟨w, hw, w631577⟩ := w439130.w181769.w412563.1 w000881 s hadm.ok Z w512847 (by nlinarith)
  set ℓ := w170394 (v066965 s) s.w900349
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ v066965 s := by unfold v066965; positivity
    have w160814 : ((s.w900349 : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (v066965 s) s.w900349).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, w160814]
    exact max_le (by nlinarith) (by linarith)
  have hF : w225675 (w851296 A.tow058570 Z) ≤ v594492 s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [w761826 w512847]; nlinarith) (by positivity)).2
  have start : w038715 d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • w851296 (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (w866599 w512847).mono (w077078 mem₁) g hg]
    · refine w953472.v586705 (by simp) fun p => ⟨?_, ?_⟩
      · rw [v746865.w817772, w379801.w460046, w379801.w740514 _ w512847, ← w405871 p.1 w512847, w903466.v039638]
        have h1 := (w586893 p.1 w _).trans w631577
        have h2 : s.lam * s.w109547 1 = 1 := by
          rw [Sc.w109547, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.w420401 p.1 w) (y := A.w420401 p.1 (w851296 A.tow058570 Z))]
      · have := w694053 (T.low p) c₁ (w352537 hadm p).1 (w352537 hadm p).2.1 w424931 w423175 mem₁
        convert this using 2
        simp
    · exact w340821
    · have hw' : w225675 w ≤ v594492 s / 20 + s.w109547 1 := by
        have : w225675 w ≤ w225675 (w851296 A.tow058570 Z) + dist w (w851296 A.tow058570 Z) :=
          (dist_triangle w (w851296 A.tow058570 Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.w109547 1 ≤ v594492 s / 20 := by simpa [Sc.w109547] using hinv
      have h3 : w225675 (ℓ • w) ≤ s.lam * v594492 s / 10 := by
        rw [w889675]
        nlinarith [ℓ.2, w603083 w]
      have h4 := pow_le_pow_left₀ (w603083 _) h3 2
      push_cast
      linarith
  have bound : ∀ k, w038715 d T k → 50 * v874003 n a s ^ 2 * k ≤ v594492 s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (v918804 n a s ^ 2 / 2) * (100 * v594492 s ^ 2) ≤ (s.lam * v594492 s / 10) ^ 2 * (100 * v594492 s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w225675 u)]) (by positivity)
    have h2 : (k : ℝ) * (v918804 n a s ^ 2 / 2) * (100 * v594492 s ^ 2) = 50 * v874003 n a s ^ 2 * k * s.lam ^ 2 := by
      rw [w240723]; field_simp; ring
    have h3 : (s.lam * v594492 s / 10) ^ 2 * (100 * v594492 s ^ 2) = v594492 s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine v478784 ⌊v594492 s ^ 4 / (50 * v874003 n a s ^ 2)⌋₊ start (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, w243059, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, w772462, w423365, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, w243059, hN⟩)
  rw [← w240723] at hΨ hτ
  rw [← hti] at w772462 w423365
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w254702 : w225675 u ≤ 3 / 2 * s.lam * v594492 s := by
    have h2 : w225675 u ^ 2 ≤ (s.lam * v594492 s / 10) ^ 2 := by nlinarith [mul_nonneg w532320 (sq_nonneg (v918804 n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) w846707
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' w115439 hst w554030 hper using w467914 T hd hadm hS (by linarith) (by linarith) w254702 w243059
  by_cases w619423 : ∃ i, v918804 n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := w619423
    obtain ⟨c', hc', w102522⟩ := w385884 w423175 w713276 c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, w115439 i,
      w985891 (w786642 (hst i) ?_ ?_ ?_ ?_ ?_) hc', w102522, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [w554030 i]
  · left
    have w740289 : ∀ i, Ψ i ≤ v918804 n a s ^ 2 := fun i => not_lt.1 fun h => w619423 ⟨i, h⟩
    have w551961 : 0 ≤ v918804 n a s := by linarith
    refine ⟨c, I, u, uo, w786642 hS (by linarith) (by linarith) w423365 (by linarith) (by linarith), w243059,
      (w953472.w104199 hper).mono w772462 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (w740289 i)).trans_eq (Real.sqrt_sq w551961)
    linarith

end w439130.E.w999802
