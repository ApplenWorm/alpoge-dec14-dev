import P.M15912

set_option autoImplicit false

noncomputable section
namespace w228282.w557246

lemma w899692 {α : Type} [LinearOrder α] (f : ℤ → α) {n : ℕ} (hn : 0 < n) (hf : ∀ a k, f (a + n * k) = f a) :
    ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a, -, ha⟩ := (Finset.Icc (0 : ℤ) n).exists_max_image f ⟨0, by simp⟩
  refine ⟨a, fun b => ?_⟩
  rw [← Int.emod_add_mul_ediv b n, hf]
  exact ha _ (Finset.mem_Icc.2 ⟨Int.emod_nonneg _ (by omega), (Int.emod_lt_of_pos _ (by omega)).le⟩)

section
variable {A G : Type} [AddCommGroup A] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
lemma w755921 {a b : G} (h : a + a ≤ b + b) : a ≤ b := by
  by_contra! c
  exact (add_lt_add c c).not_ge h
structure w553413 (f : A → G) (ε : G) : Prop where
  pos : 0 ≤ ε
  even : ∀ a, f (-a) = f a
  up : ∀ P Q, f (P + Q) + f (P - Q) ≤ ε + (f P + f P + f Q + f Q)
  lo : ∀ P Q, f P + f P + f Q + f Q ≤ ε + (f (P + Q) + f (P - Q))
variable {f : A → G} {ε : G}
lemma w553413.v480196 (h : w553413 f ε) : w553413 (fun a => -f a) ε :=
  ⟨h.pos, fun a => by rw [h.even], fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.lo P Q, fun P Q => by linear_combination (norm := (apply le_of_eq; module)) h.up P Q⟩
lemma w553413.v665726 (h : w553413 f ε) : f 0 ≤ ε := by
  have := h.lo 0 0
  rw [add_zero, sub_zero] at this
  exact w755921 (by linear_combination (norm := (apply le_of_eq; module)) this + h.pos)
lemma w553413.w192910 (h : w553413 f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (k : ℤ) :
    f (k • x) ≤ ε := by
  obtain ⟨a, ha⟩ := w899692 (fun k => f (k • x)) hn fun a k => by rw [add_smul, p]
  have h1 := h.lo (a • x) (a • x)
  rw [← add_smul, ← sub_smul] at h1
  exact (ha k).trans (w755921 (by linear_combination (norm := (apply le_of_eq; module)) h1 + ha (a + a) + ha (a - a) + h.pos))
lemma w553413.tor (h : w553413 f ε) {x : A} {n : ℕ} (hn : 0 < n) (p : ∀ a (k : ℤ), f (a + (n * k) • x) = f a) (P : A) :
    f (P + x) ≤ ε + ε + ε + f P := by
  obtain ⟨a, ha⟩ := w899692 (fun k => f (P + k • x)) hn fun a k => by rw [add_smul, ← add_assoc, p]
  have h1 := h.lo (P + a • x) (a • x)
  rw [add_assoc P, ← add_smul, add_sub_cancel_right] at h1
  have h2 := h.v480196.w192910 hn (fun a k => by rw [p]) a
  have h3 := ha 1
  rw [one_smul] at h3
  linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h2 + h3 + ha (a + a)
lemma w553413.mul (h : w553413 f ε) (P : A) (n : ℕ) : f (n • P) ≤ (n ^ 2 + 1) • ε + n ^ 2 • f P := by
  have d : ∀ n : ℕ, f ((n + 1) • P) ≤ f (n • P) + (n + 1) • ε + (2 * n + 1) • f P := fun n => by
    induction n with
    | zero => rw [zero_add, one_smul, zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.v480196.v665726
    | succ n ih =>
      have := h.up ((n + 1) • P) P
      rw [← succ_nsmul, show (n + 1) • P - P = n • P by module] at this
      linear_combination (norm := (apply le_of_eq; module)) this + ih
  induction n with
  | zero => rw [zero_smul]; linear_combination (norm := (apply le_of_eq; module)) h.v665726
  | succ n ih => linear_combination (norm := (apply le_of_eq; module)) d n + ih + nsmul_nonneg h.pos n
lemma w553413.w747341 (h : w553413 f ε) (a b y : A) :
    f (a + b + y) - f (a + b - y) ≤ f (a + y) - f (a - y) + (f (b + y) - f (b - y)) + (ε + ε + ε) := by
  have h1 := h.lo (a + b + y) (a - b)
  have h2 := h.up (a + b - y) (a - b)
  have h3 := h.up (a + y) a
  have h4 := h.lo (a - y) a
  have h5 := h.up (b + y) b
  have w911673 := h.lo (b - y) b
  rw [show a + b + y + (a - b) = a + y + a by module, show a + b + y - (a - b) = b + y + b by module] at h1
  rw [show a + b - y + (a - b) = a - y + a by module, show a + b - y - (a - b) = b - y + b by module] at h2
  rw [add_sub_cancel_left] at h3 h5
  rw [sub_sub_cancel_left, h.even] at h4 w911673
  exact w755921 (by linear_combination (norm := (apply le_of_eq; module)) h1 + h2 + h3 + h4 + h5 + w911673)
lemma w553413.v078602 (h : w553413 f ε) {r : ℕ} (p : Fin r → A) {β : G} (w564077 : 0 ≤ β) (h1 : ∀ i, f (p i) ≤ β ∧ -f (p i) ≤ β)
    (h2 : ∀ i i', i ≠ i' → f (p i + p i') ≤ β ∧ -f (p i + p i') ≤ β) (n : ℕ) (m : Fin r → ℤ) (hm : ∑ i, |m i| ≤ n) :
    f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) := by
  have w := add_nonneg w564077 h.pos
  have e := h.pos
  have w277002 : ∀ i i', f (p i + p i') - f (p i - p i') ≤ 6 • β + 3 • ε ∧ f (p i - p i') - f (p i + p i') ≤ 6 • β + 3 • ε := by
    intro i i'
    obtain ⟨a1, a2⟩ := h1 i
    obtain ⟨a3, w560602⟩ := h1 i'
    have u := h.up (p i) (p i')
    have l := h.lo (p i) (p i')
    by_cases c : i = i'
    · subst c
      rw [sub_self] at u l ⊢
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) u + a1 + a1 + a1 + a1 + h.v480196.v665726 + h.v480196.v665726 + w564077 + w564077,
        by linear_combination (norm := (apply le_of_eq; module)) l + a2 + a2 + a2 + a2 + h.v665726 + h.v665726 + w564077 + w564077⟩
    · obtain ⟨w531508, w142267⟩ := h2 i i' c
      exact ⟨by linear_combination (norm := (apply le_of_eq; module)) l + w531508 + w531508 + a2 + a2 + w560602 + w560602 + e + e, by linear_combination (norm := (apply le_of_eq; module)) u + w142267 + w142267 + a1 + a1 + a3 + a3 + e + e⟩
  have w747348 : ∀ s t, (∃ i, s = p i ∨ s = -p i) → (∃ i, t = p i ∨ t = -p i) → f (s + t) - f (s - t) ≤ 6 • β + 3 • ε := by
    rintro _ _ ⟨i, rfl | rfl⟩ ⟨i', rfl | rfl⟩
    · exact (w277002 i i').1
    · rw [← sub_eq_add_neg, sub_neg_eq_add]; exact (w277002 i i').2
    · rw [show -p i + p i' = -(p i - p i') by module, show -p i - p i' = -(p i + p i') by module, h.even, h.even]
      exact (w277002 i i').2
    · rw [show -p i + -p i' = -(p i + p i') by module, show -p i - -p i' = -(p i - p i') by module, h.even, h.even]
      exact (w277002 i i').1
  suffices k : (∀ t, (∃ i, t = p i ∨ t = -p i) →
      f (∑ i, m i • p i + t) - f (∑ i, m i • p i - t) ≤ (6 * n) • (β + ε)) ∧
      f (∑ i, m i • p i) ≤ (2 * (n ^ 2 + 1)) • (β + ε) from k.2
  have z : ∀ n : ℕ, (∀ t, (∃ i, t = p i ∨ t = -p i) → f (0 + t) - f (0 - t) ≤ (6 * n) • (β + ε)) ∧
      f 0 ≤ (2 * (n ^ 2 + 1)) • (β + ε) := fun n =>
    ⟨fun t _ => by rw [zero_add, zero_sub, h.even, sub_self]; exact nsmul_nonneg w _,
      by linear_combination (norm := (apply le_of_eq; module)) h.v665726 + w564077 + nsmul_nonneg w (2 * n ^ 2 + 1)⟩
  induction n generalizing m with
  | zero =>
    have : ∀ i, m i = 0 := fun i => abs_nonpos_iff.1
      ((Finset.single_le_sum (f := fun i => |m i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hm)
    simpa only [this, zero_smul, Finset.sum_const_zero] using z 0
  | succ n ih =>
    by_cases c : ∀ i, m i = 0
    · simpa only [c, zero_smul, Finset.sum_const_zero] using z (n + 1)
    obtain ⟨i, hi⟩ := not_forall.1 c
    obtain ⟨s, hs, s1⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ |m i - s| + 1 = |m i| := by
      rcases lt_or_gt_of_ne hi with c | c
      · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos (by omega), abs_of_neg c]; ring⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg (by omega), abs_of_pos c]; ring⟩
    obtain ⟨w674330, w399631⟩ := ih (Function.update m i (m i - s)) (by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hm ⊢
      rw [Function.update_self, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      push_cast at hm; omega)
    have ex : ∑ j, m j • p j = ∑ j, Function.update m i (m i - s) j • p j + s • p i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self, Finset.sum_congr (f := fun j => Function.update m i (m i - s) j • p j) rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      module
    rw [ex]
    generalize ∑ j, Function.update m i (m i - s) j • p j = x at w674330 w399631
    have w763186 : ∃ j, s • p i = p j ∨ s • p i = -p j := ⟨i, hs.imp (fun e => by simp [e]) fun e => by simp [e]⟩
    have sβ : f (s • p i) ≤ β := by
      obtain ⟨j, e | e⟩ := w763186 <;> rw [e]
      exacts [(h1 j).1, (h.even _).trans_le (h1 j).1]
    generalize s • p i = y at w763186 sβ
    exact ⟨fun t ht => by linear_combination (norm := (apply le_of_eq; module)) h.w747341 x y t + w674330 t ht + w747348 y t w763186 ht,
      w755921 (by linear_combination (norm := (apply le_of_eq; module)) h.up x y + w674330 y w763186 + w399631 + w399631 + sβ + sβ + e + nsmul_nonneg w (2 * n + 2))⟩
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
open Classical in
def w553964 (a : Γ) : Additive Γˣ := if h : a = 0 then 0 else Additive.ofMul (Units.mk0 a h)
lemma w459166 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 a ≤ w553964 b ↔ a ≤ b := by
  rw [w553964, w553964, dif_neg ha, dif_neg hb]; rfl
lemma w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  rw [w553964, w553964, w553964, dif_neg ha, dif_neg hb, dif_neg (mul_ne_zero ha hb), ← ofMul_mul]; congr 1; ext; simp
lemma w094607 : w553964 (1 : Γ) = 0 := by rw [w553964, dif_neg one_ne_zero]; simp
lemma w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n • w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih, succ_nsmul]
end

theorem v159054 : w642562.w975152 := by
  refine ⟨6, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
  have w389279 : ∀ a b m, b = a + j m → φ b ≤ ψ a := fun a b m e => e ▸ S.le a m
  have w872992 : ∀ a b m, b = -(a + j m) → φ b ≤ ψ a := fun a b m e => by rw [e, S.even]; exact S.le a m
  have w443008 : ∀ a m, ψ (a + j m) = ψ a := fun a m => le_antisymm
    (by obtain ⟨k, hk⟩ := S.ex (a + j m); rw [← hk]; exact w389279 _ _ (m + k) (by rw [map_add, add_assoc]))
    (by obtain ⟨k, hk⟩ := S.ex a; rw [← hk]; exact w389279 _ _ (k - m) (by rw [map_sub]; abel))
  have ev : ∀ a, ψ (-a) ≤ ψ a := fun a => by
    obtain ⟨k, hk⟩ := S.ex (-a); rw [← hk]; exact w872992 _ _ (-k) (by rw [map_neg]; abel)
  have K0 : K ≠ 0 := (zero_lt_one.trans_le S.one.1).ne'
  have w702372 : lam ≠ 0 := (zero_lt_one.trans_le S.one.2).ne'
  have c0 := mul_ne_zero K0 w702372
  have kl : K * (lam * lam) ≤ K * lam * (K * lam) := by
    rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_mul_of_one_le_left' S.one.1))
  have up : ∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ K * lam * (K * lam) * (ψ P * ψ P * ψ Q * ψ Q) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex (P + Q)
    obtain ⟨b, hb⟩ := S.ex (P - Q)
    obtain ⟨c, hc⟩ := S.cls (a + b)
    obtain ⟨d, hd⟩ := S.cls 0
    obtain ⟨m, hm⟩ := S.w404077 (P + Q + j a) (P - Q + j b) (j (a + b + (2 : ℤ) • c)) (j (0 + (2 : ℤ) • d))
      (-P - j (a + b + c + d)) (by simp only [map_add, map_zsmul, map_zero]; module)
    rw [ha, hb] at hm
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul'
      (w389279 Q (P + Q + j a + (-P - j (a + b + c + d)) + H • j m) (H • m - b - c - d) (by
        simp only [map_add, map_sub, map_zsmul]; module))
      (w872992 Q (P - Q + j b + (-P - j (a + b + c + d)) + H • j m) (a + c + d - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (w872992 P (j (a + b + (2 : ℤ) • c) + (-P - j (a + b + c + d)) + H • j m) (d - c - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module)))
      (w872992 P (j (0 + (2 : ℤ) • d) + (-P - j (a + b + c + d)) + H • j m) (a + b + c - d - H • m) (by
        simp only [map_add, map_sub, map_zsmul, map_zero]; module))
    calc _ ≤ ψ (P + Q) * ψ (P - Q) * ((lam * _) * (lam * _)) := le_mul_of_one_le_right' (one_le_mul hc hd)
      _ = lam * lam * (ψ (P + Q) * ψ (P - Q) * φ (j (a + b + (2 : ℤ) • c)) * φ (j (0 + (2 : ℤ) • d))) := by ac_rfl
      _ ≤ lam * lam * (K * (ψ Q * ψ Q * ψ P * ψ P)) := mul_le_mul' le_rfl (hm.trans (mul_le_mul' le_rfl e))
      _ = K * (lam * lam) * (ψ P * ψ P * ψ Q * ψ Q) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have lo : ∀ P Q, ψ P * ψ P * ψ Q * ψ Q ≤ K * lam * (K * lam) * (ψ (P + Q) * ψ (P - Q)) := fun P Q => by
    obtain ⟨a, ha⟩ := S.ex P
    obtain ⟨b, hb⟩ := S.ex Q
    obtain ⟨m, hm⟩ := S.w404077 (P + j a) (P + j a) (Q + j b) (-(Q + j b)) (-(P + j a)) (by module)
    rw [S.even, ha, hb] at hm
    have z := (w389279 0 (P + j a + -(P + j a) + H • j m) (H • m) (by rw [map_zsmul]; module)).trans S.up
    have e := mul_le_mul' (mul_le_mul' (mul_le_mul' z z)
      (w872992 (P - Q) (Q + j b + -(P + j a) + H • j m) (a - b - H • m) (by simp only [map_sub, map_zsmul]; module)))
      (w872992 (P + Q) (-(Q + j b) + -(P + j a) + H • j m) (a + b - H • m) (by
        simp only [map_add, map_sub, map_zsmul]; module))
    calc _ ≤ K * (lam * lam * ψ (P - Q) * ψ (P + Q)) := hm.trans (mul_le_mul' le_rfl e)
      _ = K * (lam * lam) * (ψ (P + Q) * ψ (P - Q)) := by ac_rfl
      _ ≤ _ := mul_le_mul' kl le_rfl
  have c1 : 1 ≤ K * lam := one_le_mul S.one.1 S.one.2
  simp only [mul_assoc _ K lam]
  generalize K * lam = c at c0 c1 up lo
  have cp : 0 ≤ w553964 c := w094607 (Γ := Γ) ▸ (w459166 one_ne_zero c0).2 c1
  have Q : w553413 (fun a => w553964 (ψ a)) (w553964 c + w553964 c) := ⟨add_nonneg cp cp,
    fun a => congrArg w553964 (le_antisymm (ev a) (by simpa using ev (-a))),
    fun P Q => by simpa [w309752, h0, c0] using (w459166 (by simp [h0]) (by simp [h0, c0])).2 (up P Q),
    fun P Q => by simpa [w309752, h0, c0] using (w459166 (by simp [h0]) (by simp [h0, c0])).2 (lo P Q)⟩
  have w550517 : c * c ≤ c ^ 6 := by rw [← sq]; exact pow_le_pow_right₀ c1 (by norm_num)
  have sq' : ∀ a b : Γ, (a * b) ^ 2 = a * a * b * b := fun a b => by rw [sq]; ac_rfl
  refine ⟨fun P Q => ⟨sq' _ _ ▸ (up P Q).trans (mul_le_mul' w550517 le_rfl), sq' _ _ ▸ (lo P Q).trans (mul_le_mul' w550517 le_rfl)⟩,
    fun P x n hn ⟨m, hm⟩ => ?_, fun P n => ⟨?_, ?_⟩, fun r p B m n w971503 h1 h2 hm => ?_⟩
  · rw [← w459166 (h0 _) (by simp [h0, c0]), w309752 (by simp [c0]) (h0 _), w814998 c0]
    have := Q.tor hn (x := x) (fun a k => by
      rw [mul_comm, mul_smul, natCast_zsmul, ← hm, ← map_zsmul, w443008]) P
    linear_combination (norm := (apply le_of_eq; module)) this
  · rw [← w459166 (by simp [h0]) (by simp [h0, c0]), w309752 (by simp [c0]) (h0 _), w814998 c0, w814998 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.v480196.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · rw [← w459166 (h0 _) (by simp [h0, c0]), w309752 (by simp [c0]) (by simp [h0]), w814998 c0, w814998 (h0 _)]
    linear_combination (norm := (apply le_of_eq; module)) Q.mul P n + nsmul_nonneg cp (4 * (n ^ 2 + 1))
  · have w858269 : B ≠ 0 := (zero_lt_one.trans_le w971503).ne'
    have bp : 0 ≤ w553964 B := w094607 (Γ := Γ) ▸ (w459166 one_ne_zero w858269).2 w971503
    have t : ∀ a, ψ a ≤ B ∧ 1 ≤ B * ψ a → w553964 (ψ a) ≤ w553964 B ∧ -w553964 (ψ a) ≤ w553964 B := fun a h => by
      have := (w459166 one_ne_zero (mul_ne_zero w858269 (h0 a))).2 h.2
      rw [w094607, w309752 w858269 (h0 a)] at this
      exact ⟨(w459166 (h0 a) w858269).2 h.1, by linear_combination (norm := (apply le_of_eq; module)) this⟩
    have w910061 := mul_ne_zero w858269 c0
    constructor
    · rw [← w459166 (h0 _) (pow_ne_zero _ w910061), w814998 w910061, w309752 w858269 c0]
      linear_combination (norm := (apply le_of_eq; module)) Q.v078602 p bp (fun i => t _ (h1 i)) (fun i i' c => t _ (h2 i i' c)) n m hm +
        nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))
    · rw [← w459166 one_ne_zero (mul_ne_zero (pow_ne_zero _ w910061) (h0 _)), w094607, w309752 (pow_ne_zero _ w910061) (h0 _),
        w814998 w910061, w309752 w858269 c0]
      have := Q.v480196.v078602 p bp (fun i => by simpa using (t _ (h1 i)).symm)
        (fun i i' c => by simpa using (t _ (h2 i i' c)).symm) n m hm
      linear_combination (norm := (apply le_of_eq; module)) this + nsmul_nonneg cp (2 * (n ^ 2 + 1)) + nsmul_nonneg bp (4 * (n ^ 2 + 1))

end w228282.w557246
