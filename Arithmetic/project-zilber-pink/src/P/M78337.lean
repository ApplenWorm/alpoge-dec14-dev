import P.M07759
import P.M42107
import P.M64580
import P.M54629
import P.M10043
set_option autoImplicit false
noncomputable section

section
namespace w228282.w557246
theorem w331508 : w642562.w682730 := by
  refine ⟨6, rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
end
section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
variable {g r M : ℕ}
theorem w239685 (w419095 : w055004) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r,
    w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, w204465 (M * L) c₀ T a ∈ A) →
    (∀ k, w977481 (2 * (M * L)) k ∈ A ∧ ν (w977481 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (w613553 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : v574918 (g + r), ∃ m : v574918 g, ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) ≠ 0) →
    (∀ c, ν (F.v343061 (w228282.co M) (none, c₀) T c) ≤ B) →
    (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (a : v574918 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (w204465 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : v574918 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) := by
  obtain ⟨e, w261193, tr⟩ := w557246.w331508
  refine ⟨3 * ((e + 2) * e), by rw [w261193], ?_⟩
  clear w261193
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB w871664 w470140 mul w881442 nz w974735 ⟨U, ⟨⟨U₀, w383021, w851666⟩, w732818⟩, lo⟩ a n hn
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have S := w175446 w419095 w702372 c₀ hT n0
  have co := w272772 hM hL c₀ T
  generalize w204465 (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have w040100 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : v574918 (g + r) → Γ := fun a => ν (u a)
  have w622489 : ∀ {a b k}, u a = w977481 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (w470140 k).1 _ (w871664 b), (w470140 k).2, one_mul]
  have red : ∀ (a : v574918 (g + r)) (m : v574918 g), ∃ c : w613553 g → Fin 4, φ (a + l • v504839 m) = φ (a + l • v504839 fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (w622489 (S.w443008 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, w846032, w099160]; module
  choose cm w672386 using fun a : v574918 (g + r) => Finite.exists_max fun c : w613553 g → Fin 4 => φ (a + l • v504839 fun i => ((c i : ℕ) : ℤ))
  let ψ : v574918 (g + r) → Γ := fun a => φ (a + l • v504839 fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : v574918 (g + r)) (m : v574918 g), φ (a + l • v504839 m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (w672386 a c)
  have w692547 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show v504839 (r := r) (0 : v574918 g) = 0 from (w470064 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (w454046 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := w974735 (o, fun i => ⟨q * cm ((-(4 * l)) • up (w454046 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [w040100, mul_smul, ← w099160, ← w040100]
    rfl
  have w579066 : (-(4 * l)) • up (g := g) (w454046 (none : w570889 r)) = 0 :=
    w220369 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, w454046])
  obtain ⟨-, t2, w823203, w748634⟩ := tr _ _ Γ (l • w470064 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have w258653 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (w871664 a) (w871664 b)) (w871664 c)) (w871664 d), by
          rw [mul _ (mul_mem (mul_mem (w871664 a) (w871664 b)) (w871664 c)) _ (w871664 d), mul _ (mul_mem (w871664 a) (w871664 b)) _ (w871664 c),
            mul _ (w871664 a) _ (w871664 b)]⟩
      obtain ⟨i, hi⟩ := w881442 _ (w258653 a b c d).1 _ (fun i => mul_mem (w470140 _).1 (w258653 _ _ _ _).1) (S.w404077 a b c d y h)
      rw [(w258653 _ _ _ _).2, mul _ (w470140 _).1 _ (w258653 _ _ _ _).1, (w470140 _).2, one_mul, (w258653 _ _ _ _).2, mul_smul] at hi
      exact ⟨v229546 i, hi⟩, le, fun a => ⟨_, rfl⟩, w579066 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := w383021.2 m
      choose k hk using h
      have := lo _ (w851666 c hc)
      rw [← co, w579066, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • v504839 _
      rw [← w099160, ← w099160, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have w617143 : 1 ≤ K * B := one_le_mul hK hB
  have w066048 : ∀ o, ψ ((-(4 * l)) • up (w454046 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (w454046 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ w617143)), by
      obtain ⟨c, hc⟩ := w732818 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((w692547 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • v504839 _ = _
      rw [w099160, ← hl']; module⟩
  have e1 : ∀ i : Fin r, w454046 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [w454046, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (w454046 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine w220369 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, w454046, a1, h.ne]
    · simp [up, w454046, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := w748634 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ w617143)) (fun i => e1 i ▸ w066048 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ w066048 _
      · rw [add_comm]; exact e2 i' i h ▸ w066048 _) (by simpa [hN'] using hn)
  have w188036 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [w794261 fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [w188036] at s1 s2
  have sh : ∀ m : v574918 g, φ (N • a + l • v504839 m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • v504839 m) := fun m => by
    obtain ⟨k, hk⟩ := w489325 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • v504839 m + (2 * (2 * l)) • v504839 (v780494 a))
    refine Eq.trans (congrArg φ ?_) ((w622489 hk).trans (w622489 (S.w443008 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', w546601 a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨w624511, w886459⟩ := w823203 a N
  have w314287 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ w617143 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero w314287
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(w692547 a).trans (le_of_pow_le_pow_left₀ w314287 zero_le' (w624511.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' w314287).1 (s2.trans ((mul_le_mul' le_rfl w886459).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl
theorem w961590 (w419095 : w055004) : ∃ e : ℕ, e = 144 ∧ ∀ g r M (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r,
    w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.v343061 (w228282.co M) (none, c₀) T c) ≤ B) →
    (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (a : v574918 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (w204465 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : v574918 g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) := by
  obtain ⟨e, w261193, h⟩ := w239685 w419095
  refine ⟨e, w261193, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, w123882 w702372, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (w175446 w419095 w702372 c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [w099160, ← mul_smul, mul_comm _ (2 : ℤ)])⟩
end w228282.w642562.K
end
section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 w357067 w418758 w488775 w497977 w538570)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem w435221 (w419095 : w055004) (r : ℕ) : ∃ E : ℕ, E = 288 * (r ^ 2 + 1) ∧ ∀ g M m (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ w982834 g r,
    w228282.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : w247873 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.v343061 (w228282.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, w357067 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → w357067 T w 1 1 → 0 < D →
    (∃ U, w161086 U ∧ ∀ c ∈ U, ∃ f, w418758 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : v574918 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = w204465 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ w455416 T ∧ w357067 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, w261193, w991681⟩ := w961590 w419095
  obtain ⟨e', w866305, gb⟩ := w239685 w419095
  refine ⟨(e + e') * (r ^ 2 + 1), by rw [w261193, w866305], ?_⟩
  clear w261193 w866305
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx w314287 w015879 hξ w579066 hw w109557 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have w500984 : j w ≠ 0 := (map_ne_zero j).2 w579066
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = w059768 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have w966260 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have w747348 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O w966260)).2 (w250134.w868482 _ N)
    have w583709 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O w500984)).2 ((O.valuation_le_one_iff _).2 h2))
    have w462446 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O w966260), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact w991681 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ w747348) w583709) (fun c => hx c ▸ (w462446 _).trans
        ((le_self_pow₀ w747348 w109557.ne').trans (le_mul_of_one_le_right' w583709))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, w160708⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O w500984) X), mul_one, ← map_pow,
        ← map_pow j, ← w160708, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (w250134.w746376 w747348 w462446 (w250134.w172155.v527400 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize w745764 : e' * (r ^ 2 + 1) = E' at hY
  have w328238 : (2 * N) ^ Y * w ^ Y * y ∈ w455416 T := w250134.w034976.2 fun O hO => by
    obtain ⟨O, rfl⟩ := w557246.w281723 j O
    have h2 : j w ∈ O := w250134.w034976.1 hw.1 _ hO
    have := (vb O (fun i => w250134.w034976.1 (hξ i).1 _ hO) h2 _ r (w065923 M ha)).1
    rw [w202543 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (w215329 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (w215329 (pos O w966260) (w250134.w868482 _ N) (show D * E ≤ Y by omega)))
      (w215329 (pos O w500984) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨w328238, mul_mem hw.1 w328238, fun φ ρ r1 r2 => ?_⟩
  by_cases w085608 : val φ w = 0
  · rw [w250134.v939105 φ hw.w564880 (w250134.w727165 w328238), w085608, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := w674952 (j.comp (w377109 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.w564880⟩ w500984
    (by rwa [← w250134.w273828])
  replace hψ : ∀ b ∈ w377109 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (w250134.w273828 φ hb).symm⟩
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : w377109 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : v574918 (g + r), w204465 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : v574918 g, 1 ≤ O.valuation (w204465 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • v504839 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => w250134.w475784 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, w250134.w058158 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).w564880⟩) (h1 ⟨w, hw.w564880⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N w314287.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      w250134.w475784 w500984 (h1 ⟨w, hw.w564880⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have w871664 : ∀ a, w204465 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have w714578 : ∀ i, ξ i ∈ w377109 T := fun i => w250134.w818435 w314287 (hξ i).w564880
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 w085608
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have w704652 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (w538570 X) (one_le_pow₀ r1)
  have w113818 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (w250134.v570682 φ w314287 (w714578 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, w641236, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have w553221 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ w704652 w109557.ne').trans (le_mul_of_one_le_left (by positivity) (w538570 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w641236))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (w704652.trans w553221)) w871664 (fun k => by
      have w470140 := mem _ fun O _ _ => w869851 w702372 k O
      exact ⟨w470140, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← w250134.v855644 ψ w470140, w123882 w702372, w250134.v511997]) (by positivity))⟩)
    (fun p hp q hq => by simp only [w250134.v939105 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, w250134.v939105 ψ (natCast_mem A _) hp, w250134.v009364,
        w250134.v082918 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, w871664 _⟩,
        (w250134.w273828 ψ (w871664 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (w714578 _)).2]; exact (w113818 _).trans w553221)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, w160708⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) w160708
      simp only [w250134.v939105 φ (w714578 _) (w250134.w713358 _ w714578 f), w250134.w921950 φ w714578, w250134.v855644 φ hw.w564880, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (w714578 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ w704652 w113818⟩ _ r (w065923 M ha)).1
  have w989778 := w871664 ((M : ℤ) • a)
  rw [w202543 hM, ← hy] at this w989778
  rw [w745764, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have w929975 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ w377109 T := mul_mem hw.w564880 (mul_mem (natCast_mem _ _) (pow_mem hw.w564880 Y))
  rw [← (hψ _ (mul_mem hw.w564880 (w250134.w727165 w328238))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, w250134.v939105 ψ (hψ _ w929975).1 w989778, (hψ _ w929975).2, w250134.v939105 φ hw.w564880 (mul_mem (natCast_mem _ _)
    (pow_mem hw.w564880 Y)), w250134.v939105 φ (natCast_mem _ _) (pow_mem hw.w564880 Y), w250134.v855644 φ hw.w564880, w250134.v009364, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 w015879) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at w704652
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]
end w228282.w642562.K
end
section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 w357067 w418758 w488775 w497977 w538570)
open w810138.w527224.I (w791833)
open MvPolynomial (aeval)
variable {g r M m : ℕ}
theorem w950634 (w419095 : w055004) (w606828 : w785727) (aut : F.w781405) : w566166 := by
  intro g r M m n lv R₀ hB₀ hg₀ hr₀ w140021 hm₀ _
  classical
  have M0 := w651982 lv
  obtain ⟨E, w261193, hE⟩ := w435221 w419095 r
  let w387513 : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (w247873 g r M) + g + X) * E
  let q := Fintype.card (w613553 (g + r) × w613553 (g + r))
  have w397505 : w299695.w086616 _ w387513 := ((((((((w299695.w086616.const 2).mul (w299695.w086616.v011996.mul w299695.w086616.v011996)).add ((w299695.w086616.const 2).mul w299695.w086616.v011996)).add (w299695.w086616.const 1)).add
    (w299695.w086616.const _)).add (w299695.w086616.const g)).add w299695.w086616.v011996).mul (w299695.w086616.const E))
  have w747348 := (w299695.w086616.const 32).mul (w299695.w086616.v011996.pow 2)
  have w583709 := (w299695.w086616.const (8 * M ^ 2)).mul (w747348.pow q)
  obtain ⟨c, w461579, hc⟩ := w299695.w086616.ex <| (((((w397505.add (w299695.w086616.const 1)).add (w299695.w086616.v011996.mul w397505)).add ((((w299695.w086616.const 2).mul w299695.w086616.v011996).add (w299695.w086616.const 3)).mul
    w397505)).add w299695.w086616.v011996).add (w299695.w086616.v011996.mul (w747348.mul (w583709.mul w583709)))).add ((w299695.w086616.const (m + 1)).add ((w299695.w086616.const 2).mul
      ((((w299695.w086616.const 4).mul w299695.w086616.v011996).pow (g + g)).mul ((((w299695.w086616.const 8).mul w299695.w086616.v011996).add (w299695.w086616.const 1)).pow r))))
  have w887801 := w056784.R.w286677 hB₀ hg₀ hr₀ w140021
  have w680500 : q ≤ w299695.E 2 R₀ := w056784.R.w888683 (hB₀.E 1) (w056784.R.w502888 hB₀ hg₀ hr₀)
  refine ⟨c, (by refine w299695.up (w299695.v791119 (k := 2) hB₀ ?_) (by norm_num); rw [w461579, w261193]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)), ?_⟩
  clear w461579 w261193 w887801 w680500
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨w468464, w097175, ⟨Q, sQ, w137746⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, w570428, w337609, w012213⟩, ok⟩
  have c1 := hc X w468464
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have w702372 := odd.pos
  obtain ⟨w022064, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have w579066 : w ≠ 0 ∧ w357067 T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨w097175.basis.1.ne_zero 0, w357067.v910903 0⟩, ⟨one_ne_zero, w357067.v122109.mono zero_le_one le_rfl⟩]
  let U : Bool → v574918 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have w582664 : ∀ b, cond b G.T' G.T ∈ w982834 g r ∧ w228282.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.v343061 (w228282.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = w204465 l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (w012213 c).1, fun a => (sU a).1⟩, ⟨s2, w570428, fun c => (w012213 c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : w720778 l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (w582664 b).1 (w582664 b).2.1 _ L T ξ G.j
    _ w N X _ (w387513 X) (w582664 b).2.2.1 w097175.pos w097175.le w097175.hs w579066.1 w579066.2 (by omega)
    (by simpa only [← w137746] using w821348 ty sQ le_rfl b) le_rfl l a _ w702372 (w906692 ha) ((w582664 b).2.2.2 a)
  generalize w387513 X = Y at hU c1
  have w084578 : ∀ k, G.ζ l k ∈ w455416 T := fun k => w250134.w034976.2 fun O _ => by
    obtain ⟨O, rfl⟩ := w557246.w281723 G.j O
    exact ValuationSubring.mem_comap.2 (w022064 k ▸ w869851 w702372 k O)
  have int : ∀ b a, w720778 l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ w455416 T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (w250134.w237514 T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (v436134 T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | w720778 l a} ∪ G.U' l '' {a | w720778 l a})
  have w067778 : ∀ E : IntermediateField (v436134 T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, w250134.w176578 T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have w314287 : (N : L) ≠ 0 := Nat.cast_ne_zero.2 w097175.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × w962288 g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if w720778 l (v604374 p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (v604374 p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (v436134 T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (v436134 T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, w022064, w022064, w292825.w574779, w292825.w574779, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, w720778 l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := w855977 w702372 (w175446 w419095 w702372 c₀ (w582664 b).1 (w582664 b).2.1) ha
        rw [← w022064, ← (w582664 b).2.2.2, ← (w582664 b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero w579066.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero w314287)))
          (pow_ne_zero _ w579066.1)) (mul_assoc w _ _ ▸ w067778 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ w314287 (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (w067778 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (v436134 T) L := w097175.basis.isAlgebraic_field
  have fd : FiniteDimensional (v436134 T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨w084578, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have w066048 : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨w066048.ne'⟩
    have pr := w292825.w922891 w066048
    have w067778 : Countable (v436134 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have w809109 : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (v436134 T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | w720778 l a} ∪ G.U' l '' {a | w720778 l a})
    have e : G.K l T ξ = K.restrictScalars (v436134 T) := by
      rw [IntermediateField.adjoin_adjoin_left, w892023.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have w501930 : FiniteDimensional (v436134 T) K := fd
    have w635076 : FiniteDimensional E K := Module.Finite.right (v436134 T) E K
    have rk := w292825.v894845 (D := Fin (32 * l ^ 2) × v593690 g r M l × v593690 g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = w731930 c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = w731930 c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := w292825.w625226 aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := w494647 w606828 w419095 lv w702372 s1 n1 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := w494647      w606828 w419095 lv w702372 s2 w570428 (σ := s) (w337609 ▸ fx _) fun c => (w012213 c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, w022064, w292825.w574779, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (v436134 T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have w747348 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have w583709 : Fintype.card (v593690 g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w747348 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (w097175.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul w747348 (Nat.mul_le_mul w583709 w583709)))
  · intro l' hl'
    obtain ⟨w200568, w812793⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right w702372
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [w022064, w200568, w977481, w977481]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, w854784 ha p, G.j.injective (by rw [(sU _).1, (w812793 _).1, w202543 p0])⟩))
    · exact sub _ (.inr ⟨_, w854784 ha p, G.j.injective (by rw [(sU _).2, (w812793 _).2, w202543 p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (w097175.hs i).mono (by omega) ((w488775.w504903 X).le (by omega))
    · refine w357067.mono (D := 0) (B := 1) ⟨w084578 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (w538570 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← w250134.v855644 φ (w250134.w727165 (w084578 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, w022064, w123882 w702372, map_one]), w250134.v511997]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((w488775.w504903 _).le (by omega))
      · exact w357067.v665726 (by positivity)
end w228282.w642562.K
end
