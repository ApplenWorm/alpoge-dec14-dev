import P.M36061
import P.M42107
import P.M05512
import P.M90310
import P.M11649
import P.M81163
set_option autoImplicit false
noncomputable section
section
namespace w228282.w557246
theorem w672100 : w642562.w644423 := by
  refine ⟨6, le_rfl, fun 𝔸 Λ Γ _ _ _ j H K lam φ ψ S h0 => ?_⟩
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
theorem w228035 (w419095 : w055004) (tr : w644423) : ∃ e : ℕ, e ≤ 144 ∧ ∀ g r M (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r,
    w228282.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, w204465 (M * L) c₀ T a ∈ A) →
    (∀ k, w977481 (2 * (M * L)) k ∈ A ∧ ν (w977481 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (w613553 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : v574918 (g + r), ∃ m : v574918 g, ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) ≠ 0) →
    (∀ c, ν (F.v343061 (w228282.co M) (none, c₀) T c) ≤ B) →
    (∃ U, w161086 U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.v343061 (w228282.co M) (none, c₀) T c)) → ∀ (a : v574918 (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (w204465 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : v574918 g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (w204465 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • v504839 m)) := by
  obtain ⟨e, w727708, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), by nlinarith, ?_⟩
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
end w228282.w642562.K
end
section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w228282.w205746 (w161593 v558972 w793557)
open w810138.w250134 (w497977)
variable {g r M : ℕ}
theorem w287539 : w205746.Ext → w580425.w610694 := by
  rintro ⟨-, -, -, -, -, ⟨-, -, -, -, w841755, gc⟩, -, w731638, -⟩ g
  rintro M ⟨c, 𝒯, G⟩ r T k σ ⟨hT, _, hz, hk⟩ hσ
  have hM := G.w441847.1
  have B := w841755 g r M c 𝒯 G
  obtain ⟨T₁, u, m, -, -, s, s0, hs⟩ := gc g r M hM G.w670872 σ (by
    rw [w810138.w954241.w317357, map_pow]; exact congrArg (· ^ 4) (hσ _ hz)) T hT
  obtain ⟨c₀, n0⟩ := (B.off T hT).2 none
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, e⟩ := B.sep T₁ m.tgt T hT ⟨_, div_ne_zero n0 (mul_ne_zero s0 n1), funext fun c => by
    have := hσ _ (hk c (none, c₀))
    rw [map_div₀, div_eq_div_iff n1 n0] at this
    rw [hs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : w467740 (g + r), w419489 ε ∧ w217070 (2 * M) (w769232 ε.1) 1 ∧ v089970 γ.1 T₁ = v089970 ε.1 T₁ := by
    obtain a | ⟨rfl, a⟩ := (B.w602365 γ hγ).1
    · exact ⟨γ, ((B.mem γ).1 hγ).1, a, rfl⟩
    · exact ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, fun j => j.elim0, w954241.w228789 a, (w954241.w680580 _ _).symm⟩
  have w066881 : w219914 σ T (v089970 ε.1 T₁) fun N => ε.1 * u N := ((w731638 g r).1 _ _ _ _ m).2.1 _ _ _
    ((w731638 g r).2 ε e0 (w047994.w628060 (G.w441847.2.1.mul_left 2) e1) T₁ m.tgt)
  exact ⟨_, (e.trans e2).symm ▸ w066881⟩
theorem w583607 : w205746.Ext → w205746.w559384 := by
  rintro ⟨-, -, -, -, -, ⟨-, w747348, -⟩, -⟩ g R₀ hR hg
  obtain ⟨e, w727708, gb⟩ := w228035 w954241.w427287 w557246.w672100
  replace w727708 : e ≤ R₀ := w727708.trans (le_trans (by norm_num) hR)
  refine ⟨(Fintype.card (w613553 g → Fin 2) + (g + 1)) * e, (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun r M h4 hM T hT c₀ n0 N n x m hN hm Γ _ ν t hp => ?_⟩
  rw [← (((w747348 g r).1 T hT).2.2.2 M (none, c₀)).2] at n0 ⊢
  obtain ⟨p, hR⟩ := @Finite.exists_max _ _ _ ⟨(0, (none, c₀), (none, c₀))⟩ _
    fun p : Fin 2 × w247873 g r M × w247873 g r M => ν (![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2)
  obtain ⟨R, w316332⟩ : ∃ R, R = ν (![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2) := ⟨_, rfl⟩
  rw [← w316332] at hR
  have w575353 : ∀ a b, ν (w228282.co M T a / w228282.co M T b) ≤ R := fun a b => (congrArg ν (one_mul _).symm).trans_le (hR (0, a, b))
  have r1 : 1 ≤ R := by have := w575353 (none, c₀) (none, c₀); rwa [div_self n0, map_one] at this
  have r2 : ν (1 / 2) ≤ R := (congrArg ν (by simp [w022064, n0])).trans_le (hR (1, (none, c₀), (none, c₀)))
  have w702372 : 0 < M * N := Nat.mul_pos hM hN
  have := (gb g r M c₀ h4 hM T hT n0 N hN Γ ν ⊤ (R ^ g * t ^ Fintype.card (w613553 g → Fin 2)) R
    (one_le_mul (one_le_pow₀ r1) (one_le_pow₀ hp.1)) r1 (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * N) ^ 2) (by positivity)).1 (by
      rw [← map_pow, w123882 w702372, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ν (f i)
      refine ⟨i, ?_⟩
      rw [show x = (1 / 2) ^ g * ∑ i, f i by rw [← e, ← mul_assoc, ← mul_pow]; simp, map_mul, map_pow, mul_assoc]
      exact mul_le_mul' (pow_le_pow_left' r2 g) (w304041 hp _ hi)) (fun a => by
      obtain ⟨m, hm⟩ := (w175446 w954241.w427287 w702372 c₀ hT n0).nz a
      exact ⟨(2 : ℤ) • m, (map_ne_zero ν).2 (by rwa [w099160, ← mul_smul, mul_comm _ (2 : ℤ)])⟩) (fun c => w575353 _ _)
    ((w224524 h4 hM c₀ hT n0).imp fun U h => ⟨h.1, fun c hc => le_of_eq_of_le (by
      rw [← map_mul, F.v343061, div_mul_div_cancel₀ (h.2 c hc), div_self n0, map_one]) (mul_le_mul' (w575353 (none, c₀) c) le_rfl)⟩)
    ((M : ℤ) • ((4 : ℕ) : ℤ) • (v504839 x + up (-(N : ℤ) • m))) n (w065923 M (by
      simp only [Pi.smul_apply, Pi.add_apply, w944026, up, Sum.elim_inr, Fin.addCases_right, zero_add, smul_eq_mul, abs_mul,
        abs_neg, Nat.abs_cast, ← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) (by norm_num)))).1
  rw [w202543 hM, w954241.w473528, ← w267335 four_pos, ← w228563 w747348 hT hN, ← mul_assoc, ← pow_succ', mul_pow, ← pow_mul,
    ← pow_mul, mul_comm] at this
  refine Finset.sup_le fun i _ => ?_
  rw [Subsingleton.elim i 0, mul_assoc]
  refine this.trans (mul_le_mul' (pow_le_pow_right₀ hp.1 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    ((pow_le_pow_right₀ r1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ (Fintype.card (w613553 g → Fin 2))))).trans ?_))
  rw [w316332, ← map_pow]
  exact Finset.le_sup (f := fun p : Fin 2 × w247873 g r M × w247873 g r M => ν ((![1, 1 / 2] p.1 * w022064 (w228282.co M T) p.2) ^ _))
    (Finset.mem_univ p)
theorem w466988 : w205746.Ext → w205746.w683777 := by
  rintro ⟨-, -, -, -, -, ⟨-, w747348, -⟩, -⟩ g r M hM R₀ hR hg hr w126389
  classical
  obtain ⟨c, w229224, hc⟩ := (((w004981.const 2).mul (w004981.v011996.pow 2)).mul (((w004981.const 2).mul (((w004981.const M).mul w004981.v011996).pow 2)).pow
    (Fintype.card (w613553 (g + r) × w613553 (g + r))))).v651521 (w299695.v791119 (k := 0) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨c, w229224, fun T k _ N 𝓜 hN mk => ?_⟩
  have hT := (mk (RingEquiv.refl ℂ) fun _ _ => rfl).choose_spec.src
  have w702372 : 0 < M * N := Nat.mul_pos hM hN
  have p2 : 0 < 2 * N ^ 2 := by positivity
  have : NeZero (2 * N ^ 2) := ⟨p2.ne'⟩
  have pr := w292825.w922891 p2
  let s : v574918 (g + r) → ℂ := fun a => v956908 T fun i => (a i : ℚ) / (M * N : ℕ)
  let κ := w529675 g M × (w613553 g → Fin (2 * N ^ 2)) × 𝓜
  let a₁ : κ → v574918 (g + r) := fun p => (M : ℤ) • (v504839 (fun i => ((p.2.1 i : ℕ) : ℤ)) + up (-(N : ℤ) • p.2.2.1))
  let a₀ : κ → v574918 (g + r) := fun p => (N : ℤ) • w954241.w641847 (none, p.1)
  obtain ⟨k', fd, le, rk, mem⟩ := w230523.v414535 w230523.w468026 k (Option κ)
    (fun o => o.elim (ex (1 / (2 * N ^ 2 : ℕ))) fun p => s (a₁ p) / s (a₀ p))
    (Finset.univ.image fun (d : Fin (2 * N ^ 2) × (w613553 (g + r) × w613553 (g + r) → Fin (2 * (M * N) ^ 2))) o =>
      o.elim (ex (1 / (2 * N ^ 2 : ℕ)) ^ d.1.1) fun p => s (w514042 d.2 (a₁ p)) / s (w514042 d.2 (a₀ p))) fun σ hσ => by
    obtain ⟨u, m⟩ := mk σ hσ
    obtain ⟨z, z0, hz⟩ := m.val
    obtain ⟨d, hd⟩ := w205319 (K := 2 * (M * N) ^ 2) (by positivity) (m.row (2 * (M * N) ^ 2))
    have e : ∀ a, σ (s a) = z * s (w514042 d a) := fun a =>
      (hz _ _ (by positivity) dvd_rfl a).trans (congrArg _ (w954241.w118672 hT.1 w702372 (hd a).1 (hd a).2))
    obtain ⟨i, hi, w070244⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ (ex (1 / (2 * N ^ 2 : ℕ)))) (by
      rw [← map_pow, pr.pow_eq_one, map_one])
    refine Finset.mem_image.2 ⟨(⟨i, hi⟩, d), Finset.mem_univ _, funext fun o => ?_⟩
    cases o with
    | none => exact w070244
    | some p => simp only [Option.elim_some]; rw [map_div₀, e, e, mul_div_mul_left _ _ z0]
  refine ⟨k', fd, le, rk.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans (le_trans ?_ (hc (N + 2) (by omega))))),
    mem none, fun c₀ x m hm => ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    beta_reduce
    gcongr <;> omega
  · have w277002 : ∀ x : ℤ, 0 ≤ x % (2 * N ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
    let x' : w613553 g → Fin (2 * N ^ 2) := fun i => ⟨(x i % (2 * N ^ 2 : ℕ)).toNat,
      (Int.toNat_lt (w277002 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
    have d : ∀ i, ((2 * N ^ 2 : ℕ) : ℤ) ∣ x i - (x' i : ℕ) := fun i => by
      rw [Int.toNat_of_nonneg (w277002 _)]; exact Int.dvd_self_sub_emod
    clear_value x'
    choose y hy using d
    rw [← (((w747348 g r).1 T hT).2.2.2 M (none, c₀)).2, w228563 w747348 hT hN, w954241.w210605 hM, w267335 hN M, mul_comm N,
      w954241.w118672 hT.1 hN (b := v504839 (fun i => ((x' i : ℕ) : ℤ)) + up (-(N : ℤ) • m)) (fun i => ⟨v504839 y i, by
        rw [show x = (fun i => ((x' i : ℕ) : ℤ)) + ((2 * N ^ 2 : ℕ) : ℤ) • y from funext fun i => eq_add_of_sub_eq' (hy i),
          w846032, w099160]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩) (funext fun j => by simp), w267335 hM N]
    exact mem (some (c₀, x', ⟨m, hm⟩))
end w228282.w642562.K
end
section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w230523 (v099498 w011396 w062698)
variable {g r : ℕ}
theorem w834465 (h0 : v019152) (h1 : v998734) : w958879 ![(1 : ℂ), 1 / 2] ≤ (1 : ℕ) := by
  have := w580425.w086941 ⊥
  have a := w580425.w912336 h0 ⊥ (x := 2) (by simp) (-1)
  have b := w580425.w912336 h0 ⊥ (x := 2) (by simp) 0
  have c := ((h1.1 _ _ ![(1 : ℂ), 2] ![(1 : ℂ), 1] 1 fun Γ _ ν t p => by
    have x : (1 : Γ) ≤ v558972 ν ![(1 : ℂ), 1] := le_trans (by simp) (w393342 ν _ 0)
    have y := p.2 1 1
    rw [one_add_one_eq_two, max_self, map_one, mul_one] at y
    refine le_trans (Finset.sup_le fun i _ => ?_) (le_mul_of_one_le_right' x)
    fin_cases i
    · simpa using p.1
    · simpa using y).2 ((h0.1 _ _).2.1.2 ⟨Function.ne_iff.2 ⟨0, by simp⟩, fun i j => by
      fin_cases i <;> fin_cases j <;> simpa using isAlgebraic_one⟩) (Function.ne_iff.2 ⟨0, by simp⟩)).2
  simp only [w580425.v246913, _root_.zpow_neg_one, zpow_zero, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.cast_one, Nat.cast_zero,
    one_mul, zero_mul] at a b c ⊢
  rw [one_div, a]
  linarith
def w597180 (g r M b : ℕ) : Prop := (∀ T ∈ w982834 g r, co M T ≠ 0) ∧ ∃ c C : ℕ, c ≤ b ∧ C ≤ b ∧ ∀ (T : w300491 (g + r)) k, w580425.w313887 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : w870640) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ w851393 Z ∧
      w958879 Z ≤ C + w958879 (w022064 (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, v364617 k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (w161593 T (v099498 N x) m / ϑ)
theorem w110964 (E : Ext) (h0 : v019152) (h1 : v998734) {g r M R₀ : ℕ} (w113447 : w580425.w161820 g M) (hR : w299695.w524132 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (hM : M ≤ R₀) : w597180 g r M (w299695.E 2 R₀) := by
  have w942729 := w642562.K.w287539 E g M w113447
  obtain ⟨c₁, 𝒯, G⟩ := w113447
  have M0 := G.w441847.1
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ w982834 g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, w747348, he⟩ := w642562.K.w583607 E g R₀ hR hg
  obtain ⟨c, w583709, hc⟩ := w642562.K.w466988 E g r M M0 R₀ hR hg hr hM
  have hC := w834465 h0 h1
  refine ⟨ne, e + c, 1, (w299695.v791119 (k := 1) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), (w299695.v791119 (k := 1) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))), fun T k w794211 N n 𝓜 w314287 hm => ?_⟩
  have := w794211.2.1
  have := w580425.w086941 k
  obtain ⟨c₀, n0⟩ := (off T w794211.1).2 none
  have one : w022064 (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T w794211.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, w614456, z, w573381⟩ := hc T k N 𝓜 w314287 fun σ f => w942729 r T k σ w794211 f
  have a2 : w851393 ![(1 : ℂ), 1 / 2] := (w382528 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨w617143, w020316⟩ := h1.2.2 _ _ _ _ a2 (w382528 h0 (ne T w794211.1) w794211.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    w614456.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, w617143, by rw [w020316]; linarith,
    fun x m h => ⟨w573381 c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × w247873 g r M × w247873 g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (w393342 ν _ 0).trans (he r M G.w441847.2.1 M0 T w794211.1 c₀ n0 N n x m w314287 (hm m h) Γ ν t p)
  rw [w625244] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (w393342 ν _ (0, (none, c₀), (none, c₀)))) l))
end w228282.w557246
end
section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w230523 (v099498 w011396 w062698)
variable {g r : ℕ}
theorem w516914 : Ext → v019152 → v998734 → w524528 → w580425.w386141 := by
  intro E h0 h1 w983981 g M w113447 r R₀ hR hg hr hM
  have M0 : 0 < M := w113447.elim fun _ x => x.elim fun _ y => y.w441847.1
  obtain ⟨ne, c, C, w910061, w932599, V⟩ := w110964 E h0 h1 w113447 hR hg hr hM
  obtain ⟨c₁, w229224, b₁⟩ := (((((w868128.const (2 * M)).mul (w868128.v011996.pow 2)).add w868128.v224196).pow c).add
    (((w868128.const (c * (r ^ 2 + 1))).mul (w868128.const (C + 1 + Fintype.card (w247873 g r M)))).add
      ((w868128.v224196.mul w868128.v011996).pow (Fintype.card (w613553 g))))).v651521 (w299695.v791119 (k := 2) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨c₁, w229224, fun T k α D w794211 w837989 ⟨w109557, A, hA⟩ => ?_⟩
  obtain ⟨γ, hγ, b, s, hs, rfl⟩ := (((E.w222759.2.1 g r).1 ℚ).1 α).1 w837989
  have hT := w794211.1
  have hτ : v918804 T ∈ w499241 g := hT.2
  obtain ⟨eT, w605006, -⟩ := (E.w222759.2.2.1 g r).1 T hT
  have e' := ((E.w222759.2.2.1 g r).2.1 _ hτ (w340883 T) _ w605006).2.2.2.2 γ hγ b s hs
  rw [eT] at e'
  obtain ⟨hτ', w137440, -⟩ := ((E.fr.hL2 g).2.2.2 γ hγ).2 _ hτ
  obtain ⟨m', t1, t2, w823203, -⟩ := (E.w222759.2.2.1 g r).2.1 _ hτ' (toR γ * w340883 T + w343542 b)
    (w833695 T + v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T))) (w605006.add (IsSymm.map
    ((hs.map _).add ((((E.w222759.1 g r).1 ℝ 0 0 0 0 0 (w343542 b) (toR γ * w340883 T) 0 0).2.2.2.1).smul (2 : ℝ)⁻¹)) _))
  have w721935 : (D : ℚ) ≠ 0 := by exact_mod_cast w109557.ne'
  have w848221 : (D : ℝ) ≠ 0 := by exact_mod_cast w109557.ne'
  have en : ∀ p q, v453658 γ b s (w694113 g r p) (w694113 g r q) = A (w694113 g r p) (w694113 g r q) / D := fun p q => by
    have := congrFun (congrFun hA (w694113 g r p)) (w694113 g r q)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ w721935]
  let A₀ : v460876 g ℤ := of fun i j => A (w694113 g r (.inl i)) (w694113 g r (.inl j))
  let B : w228282.w772616 g r ℤ := of fun i j => A (w694113 g r (.inl i)) (w694113 g r (.inr (.inr j)))
  let S : w599178 r ℤ := of fun i j => A (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j)))
  have a0 : v886128 A₀ = (D : ℚ) • γ := by
    ext i j
    have : γ i j = A₀ i j / D := by simpa [v453658, w683382, A₀, B, S] using en (.inl i) (.inl j)
    rw [Matrix.smul_apply, this, smul_eq_mul, mul_div_cancel₀ _ w721935]; rfl
  have w277002 : ∀ i j, w343542 b i j = B i j / D := fun i j => by
    have : b i j = B i j / D := by simpa [v453658, w683382, A₀, B, S] using en (.inl i) (.inr (.inr j))
    rw [w343542, map_apply, this]; push_cast; rfl
  have s0 : ∀ m : Fin r → ℤ, w555943 (v708981 (w343542 s)) m / 2 = (m ⬝ᵥ S *ᵥ m : ℤ) / (2 * D : ℕ) := fun m => by
    have e1 : w343542 s = (D : ℝ)⁻¹ • S.map (Int.cast : ℤ → ℝ) + (2 : ℝ)⁻¹ • ((w343542 b)ᵀ * J (Fin g) ℝ * w343542 b) := by
      ext i j
      have : s i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j = S i j / D := by
        simpa [v453658, w683382, A₀, B, S] using en (.inr (.inl i)) (.inr (.inr j))
      rw [sub_eq_iff_eq_add] at this
      rw [← w094199, w343542, map_apply, this]
      simp only [toR, w343542, Matrix.add_apply, Matrix.smul_apply, map_apply, mul_apply, transpose_apply, smul_eq_mul]
      push_cast; ring
    have e2 := w927824 (w343542 b *ᵥ w011396 m) (w343542 b *ᵥ w011396 m)
    rw [w737881, e1, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, w030973,
      show w296653 (w343542 b *ᵥ w011396 m) (w343542 b *ᵥ w011396 m) = 0 by linarith, smul_zero, add_zero]
    simp only [w011396, dotProduct, mulVec, map_apply, smul_eq_mul]
    push_cast; ring
  have tr : ∀ X : v460876 g ℚ, toR X = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  have w150603 : ∀ X : v460876 g ℤ, v886128 X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have g1 := SymplecticGroup.mem_iff'.1 hγ
  have g2 : (toR γ)ᵀ * J (Fin g) ℝ * toR γ = J (Fin g) ℝ := by
    have := congrArg toR g1
    rwa [tr (_ * _), map_mul, map_mul, ← tr (J _ _), w094199] at this
  have w731638 : toR γ * -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) = 1 := mul_eq_one_comm.1 (by
    rw [neg_mul, mul_assoc, mul_assoc, ← mul_assoc (toR γ)ᵀ, g2, J_squared, neg_neg])
  have a1 : toR (v886128 A₀) = (D : ℝ) • toR γ := by rw [a0]; ext i j; simp [toR]
  have w969539 : ∀ i j, (-(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ)) i j =
      (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) : v460876 g ℤ) i j / D := fun i j => by
    have : toR (v886128 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ))) = (D : ℝ) • -(J (Fin g) ℝ * (toR γ)ᵀ * J (Fin g) ℝ) := by
      rw [w150603, map_neg, map_mul, map_mul, ← w150603 (J _ _), w505586, tr, map_neg, map_mul, map_mul, ← tr (J _ _), w094199,
        smul_neg, ← smul_mul_assoc, ← mul_smul_comm, ← transpose_smul, ← a1]; rfl
    have := congrFun (congrFun this i) j
    rw [Matrix.smul_apply, smul_eq_mul, toR, v886128, map_apply, map_apply, Rat.cast_intCast] at this
    rw [this, mul_div_cancel_left₀ _ w848221]
  obtain ⟨σ, n, x, w118748, key⟩ := w983981.1 g A₀ D w109557 (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change v886128 _ = v886128 _
      have : v886128 A₀ᵀ = (v886128 A₀)ᵀ := rfl
      rw [w150603, w150603, map_mul, map_mul, map_zsmul, ← w150603, ← w150603, ← w150603, this, a0, w505586, transpose_smul, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, g1, smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1; push_cast; ring)) _ hτ _ hτ' (by
    rw [a1, w137440, smul_mul_assoc, mul_smul_comm, nonsing_inv_mul_cancel_right _ _
      ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ w731638))])
  simp only [a1, smul_mulVec, inv_smul_smul₀ w848221] at key
  have w314287 : 2 * M * D ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, w049006, fd, le, w614456, w973183, w627666, w512847, ok⟩ := V T k w794211 (2 * M * D ^ 2) r (Finset.univ.image w569478)
    (Nat.pos_of_ne_zero w314287) fun m hm => by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hm
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      rcases o with _ | p
      · simp [w569478]
      · simp only [w569478, Option.elim_some]; split_ifs <;> simp
  have N2 : 2 * (2 * M * D ^ 2) ^ 2 ≠ 0 := by positivity
  rw [← e'] at m' t1 t2 w823203
  obtain ⟨w200568, ht⟩ := w941240 (k := k') h1 w627666 (div_ne_zero w118748 w049006) (ne _ m') fun p => by
    obtain ⟨a₁, e1⟩ := w335960 (N := M) (N' := M * D) ⟨D, rfl⟩ (by positivity) fun i => ((p.2 i : ℕ) : ℤ)
    obtain ⟨a₂, e2⟩ := w335960 (N := D * 1) (N' := M * D) ⟨M, by ring⟩ (by positivity) (B *ᵥ w569478 p.1)
    rw [← w360421 B w277002, w981806] at e2
    obtain ⟨a₃, w694113⟩ := w335960 (N := D * (M * D)) ⟨2, by ring⟩ w314287 (-(J (Fin g) ℤ * A₀ᵀ * J (Fin g) ℤ) *ᵥ (a₁ + a₂))
    rw [← w360421 _ w969539] at w694113
    have w033666 : v099498 (M * D) a₁ + v099498 (M * D) a₂ = toR γ *ᵥ v099498 (2 * M * D ^ 2) a₃ := by
      rw [← w694113, mulVec_mulVec, w731638, one_mulVec, w989142]
    choose x' hx using fun m => w335960 (N := 2 * D ^ 2) ⟨M, by ring⟩ w314287 (x m)
    have sh := w692129 (w913766 γ (v918804 T)) (v099498 (M * D) a₁) (w343542 b) (toR γ * w340883 T) (w833695 T + v708981 (w343542 s)) (w569478 p.1)
    rw [e2, w033666, v255247 _ (_ *ᵥ _), ← mulVec_mulVec, ← mulVec_add, w088459 (w833695 T) (v708981 (w343542 s)), add_div, s0,
      w810138.w557246.w958366] at sh
    have fin : σ / ϑ * co M (w913766 (v453658 γ b s) T) p = ∑ m, ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) *
        (ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ)) * (ex (n m / (8 * D ^ 4 : ℕ)) *
          (ex ((-w296653 (v099498 (2 * M * D ^ 2) (x' m)) (v099498 (2 * M * D ^ 2) a₃) / 2 : ℝ) : ℂ) *
            (w161593 T (v099498 (2 * M * D ^ 2) (x' m + a₃)) (w569478 p.1) / ϑ)))) := by
      have w425014 : v708981 (w343542 s + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) =
          v708981 (w343542 s) + v708981 ((2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ * w340883 T)) := Matrix.map_add _ Complex.ofReal_add _ _
      rw [w230332 E M m', w161593, t1, t2, w823203, e1, w425014, ← add_assoc]
      refine (congrArg (σ / ϑ * ·) sh).trans ?_
      have w456038 := congrArg (· * (ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) *
        ex ((-w296653 (toR γ *ᵥ v099498 (2 * M * D ^ 2) a₃) (toR γ *ᵥ w340883 T *ᵥ w011396 (w569478 p.1)) / 2 : ℝ) : ℂ) *
        (ex (w555943 (w833695 T) (w569478 p.1) / 2) * ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ))) / ϑ))
        (key (v099498 (2 * M * D ^ 2) a₃ + w340883 T *ᵥ w011396 (w569478 p.1)))
      simp only [Finset.sum_mul] at w456038
      refine Eq.trans (by ring) (w456038.trans (Finset.sum_congr rfl fun m _ => ?_))
      have w221971 : w228282.w221971 (n m / (8 * D ^ 4)) = ex (n m / (8 * D ^ 4 : ℕ)) := by push_cast; rfl
      have := w760938 (v918804 T) (v099498 (2 * M * D ^ 2) (x' m)) (w340883 T *ᵥ w011396 (w569478 p.1)) (v099498 (2 * M * D ^ 2) a₃) g2
      rw [w221971, hx, w161593, w989142, ← w555943]
      linear_combination (ex ((-w296653 (v099498 (M * D) a₁) (v099498 (M * D) a₂) / 2 : ℝ) : ℂ) * ex (n m / (8 * D ^ 4 : ℕ)) *
        (ex (w555943 (w833695 T) (w569478 p.1) / 2) * ex ((w569478 p.1 ⬝ᵥ S *ᵥ w569478 p.1 : ℤ) / (2 * D : ℕ))) / ϑ) * this
    rw [fin]
    exact v364617.v078602 _ fun m => v364617.v485831 N2 w973183 (by
      rw [show 2 * (2 * M * D ^ 2) ^ 2 = 2 * (M * D) ^ 2 * (4 * D ^ 2) by ring, pow_mul, w577079 (by positivity),
        one_pow]) (v364617.v485831 N2 w973183 (w465415 ⟨4 * M ^ 2 * D ^ 3, by ring⟩ N2 _) (v364617.v485831 N2 w973183
          (w465415 ⟨M ^ 2, by ring⟩ N2 _) (v364617.v485831 N2 w973183 (w577079 w314287 _ _)
            (ok _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
  have := w794211.2.1
  obtain ⟨al, w741901⟩ := w382528 h0 (ne T hT) w794211.2.2.2
  have p0 := w119054 h0 al
  have p1 := w391980 h0 h1 al w741901
  have D1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have w236842 := (b₁ (D + 2) (by linarith)).2
  have w087246 : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by
    push_cast; gcongr; linarith
  have w105579 : ((Finset.univ : Finset (w613553 g → Fin (2 * D))).card : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (w613553 g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr; linarith
  generalize c * (r ^ 2 + 1) = e at ht w236842
  rw [Nat.cast_add] at ht
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at w236842
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have w450000 : (0 : ℝ) ≤ Fintype.card (w247873 g r M) := Nat.cast_nonneg _
  have w358612 : (0 : ℝ) ≤ (2 * (D + 2)) ^ Fintype.card (w613553 g) := by positivity
  have w862949 : (0 : ℝ) ≤ ((2 * M : ℕ) * (D + 2) ^ 2 + 2) ^ c := by positivity
  refine ⟨k', le, w614456.trans (Nat.mul_le_mul_left _ ?_), ⟨m', fd, le w794211.2.2.1, w200568⟩, ?_⟩
  · have : (((2 * M * D ^ 2 + 2) ^ c : ℕ) : ℝ) ≤ (D + 2) ^ c₁ := w087246.trans (le_trans (le_add_of_nonneg_right (by positivity)) w236842)
    exact_mod_cast this
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right w236842 (by linarith))
    have := mul_le_mul_of_nonneg_left (w512847.trans (add_le_add le_rfl p1)) e0
    nlinarith [mul_nonneg w358612 p0, mul_nonneg w862949 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0, mul_nonneg e0 w450000]
end w228282.w557246
end
section
namespace w228282.w557246
open Matrix w810138 w228282.w205746 w228282.w205746.I
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w228282.w580425 (w427383)
open w230523 (v099498 w011396 w062698 w277309)
variable {g r : ℕ}
theorem w894644 (nz : w418755) : Ext → v019152 → v998734 → w524528 → w580425.w477125 → w280337 := by
  intro E h0 h1 w983981 w314679 g M w113447 r R₀ hR hg hr hM
  obtain ⟨ne, c, C, w910061, w932599, V⟩ := w110964 E h0 h1 w113447 hR hg hr hM
  obtain ⟨e, be, w314679⟩ := w314679 g r R₀ hR hg hr
  obtain ⟨c₁, w229224, b₁⟩ := ((w868128.v224196.add (((((w868128.const 4).mul ((w868128.v011996.pow e).pow 2)).mul w868128.v011996).add w868128.v224196).pow c)).add
    ((((w868128.const (2 * r * c)).mul ((((w868128.const r).mul w868128.v011996).pow 2).add w868128.v122109)).mul (w868128.const (C + 2))).add
      ((w868128.v224196.mul (w868128.v011996.pow e)).pow (Fintype.card (w613553 g × Fin r))))).v651521 (w299695.v791119 (k := 2) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092)))
  refine ⟨c₁, w229224, fun T k X Y q v₀ U pt q0 w073512 sp st mem => ?_⟩
  have hT := pt.1
  have hτ : v918804 T ∈ w499241 g := hT.2
  have w279962 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have w612395 := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at w612395
  obtain ⟨D, P, hD, pj, hU⟩ := w314679 _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have w109557 := pj.1
  have w848221 : (D : ℝ) ≠ 0 := by exact_mod_cast w109557.ne'
  have w358612 : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (w613553 g × Fin r) := by positivity
  have w862949 : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have w343697 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ w809299 => ?_⟩
  have a1 : w230523.w343542 (w277309 ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • w230523.w343542 (w277309 P) - (D : ℝ) • 1 := by
    ext i j
    simp only [w230523.w343542, w277309, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have w791763 : ∀ {R : Type} [CommRing R] (A : v460876 g R), w236842 (Fin r) (-A) = -w236842 (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, w118748, key⟩ := w983981.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨w109557, by
    have w042049 : Pᵀ * w236842 (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (w236842 (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [w791763, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, w042049]
    rw [pj.2.2.1]; module, by
    have : w236842 (Fin r) (w040329 (v918804 T)) * w230523.w343542 (w277309 P) = w230523.w343542 (w277309 P) * w236842 (Fin r) (w040329 (v918804 T)) := pj.2.2.2
    change _ * w230523.w343542 _ = w230523.w343542 _ * _
    rw [a1, w791763]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show w228282.w343542 (w277309 ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have w314287 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, w049006, fd, le, w614456, w973183, w627666, w512847, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero w314287)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have w277002 : ∀ i j, w343542 (w733864 q v₀) i j = v₀ i j / q := fun i j => by simp [w343542, w733864, div_eq_inv_mul]
  have w938532 : ∀ (A : w599178 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : w613553 g × Fin r → ℤ,
      v364617 k' Z (r * a) (r * a) ((∏ j, w062698 (-J (Fin g) ℤ) (v099498 N' fun i => x (i, j)) (w645496.w309952 (v918804 T))
        fun i => w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := v364617.v227210 (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => v269580 (v918804 T) (v099498 N' fun i => x (i, j)) ((w340883 T + w343542 (w733864 q v₀)) *ᵥ w011396 fun i => A i j) *
        ex (w555943 (v873229 T (w733864 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := w335960 d w314287 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := w335960 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ w314287 (v₀ *ᵥ fun i => A i j)
      rw [← w360421 v₀ w277002, w981806] at e2
      rw [v873229, w692129, e1, e2, ← w989142, mul_div_assoc]
      exact v364617.v485831 N2 w973183 (w577079 w314287 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← w375358, ← Finset.sum_div] at this
    simp only [w881130]
    exact this
  have w456816 := ((w645496.w307556 E.fr.w831488 E.fr.w587991 (w645496.v560712 E.fr.w831488) g).2 _ hτ).1
  have w540321 := nz _ _ _ _ g w456816 (w645496.v720774 g _ hτ)
  have two : ∀ A B : w599178 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • w230523.w343542 (w277309 P) - (D : ℝ) • 1) *ᵥ w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        w427383 ((w340883 T + w343542 (w733864 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ v364617 k' Z (r * a) (r * a) F ∧
      v364617 k' Z (r * a + (Finset.univ : Finset (w613553 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => w540321 fun i => w427383 ((w340883 T + w343542 (w733864 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, w456038⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have w475049 := w456038 (w427383 ((w340883 T + w343542 (w733864 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at w475049
    refine ⟨_, _, ?_, w938532 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      v364617.v078602 _ fun m => v364617.v485831 N2 w973183 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (w938532 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (w365032 _)) (pow_ne_zero _ w049006)
      have : v099498 2 (fun i => ((η j i : ℕ) : ℤ)) = w230523.w755921 (η j) := by ext i; simp [v099498, w230523.w755921]
      rw [this]; exact mul_ne_zero (w335586 _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← w475049]
      ring
  obtain ⟨r1, r2⟩ := w379688 pj hU hχ mem
  have va : ∀ a b : w228282.w772616 g r ℝ, w427383 (a + b) = w427383 a + w427383 b := fun _ _ => rfl
  have w356495 : ∀ a b : w228282.w772616 g r ℝ, w427383 (a - b) = w427383 a - w427383 b := fun _ _ => rfl
  have w684624 : ∀ (R : Type) [CommRing R] (A : w599178 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have w802905 : ∀ i j, |(1 : w599178 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, w042989, w257478, w276529, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [w802905 i j, w809299 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [w802905 i j, w809299 i j])) (by
      rw [w684624, w684624, map_add, map_sub, map_one, ← w684624, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), w356495,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ w848221]
      module)
  obtain ⟨F', G', w459039, w999378, w016685, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [w684624, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (w365032 _)] at e2
  have w419095 : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * v873229 T (w733864 q v₀)).trace +
      (∑ j, w555943 (v873229 T (w733864 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [w101533, w101533, w684624, w684624 ℂ (1 - χ), map_add, map_sub, map_one, ← w684624]
    simp only [transpose_add, transpose_sub, transpose_one, w419095, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (v873229 T (w733864 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, w810138.w557246.w958366, ← mul_assoc, mul_left_inj' (w365032 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨w200568, ht⟩ := w941240 (k := k') (x := ![1, β]) h1 w627666 (mul_ne_zero (mul_ne_zero w118748 w459039) w042989)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact w016685.mul w257478, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact w276529.mul w999378⟩)
  have := pt.2.1
  have p0 := w119054 h0 (w382528 h0 (ne T hT) pt.2.2.2.1).2
  have w392035 : (q : ℝ) ≤ Y + 2 := by exact_mod_cast w073512.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, w614456.trans (Nat.mul_le_mul_left _ ?_), by simpa using w200568 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have w105579 : ((Finset.univ : Finset (w613553 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (w613553 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have w986238 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [w986238, Nat.cast_add C] at w612395
    generalize r * a = b at ht w612395
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right w612395 (by linarith))
    have := mul_le_mul_of_nonneg_left w512847 e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg w358612 p0, mul_nonneg w862949 p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]
end w228282.w557246
end
section
namespace w228282.w624930
open Matrix Complex w810138 w228282.w580425
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w228282.w205746 (w816339 v998734 Le w733864 v873229)
open w228282.B (w914363 w097175 w569478 v054026 w283547)
variable {g r M : ℕ}
theorem w223620 : w205746.Ext → v019152 → v998734 → w525094 → w557457 → w205746.w280337 → w477947 := by
  intro X h0 h1 w358304 hds beta g₁
  intro M w113447 g₀ r R₀ hR hg₀ hg₁ hr w126389
  obtain ⟨c₂, w167458, hb⟩ := beta g₁ M w113447 r R₀ hR hg₁ hr w126389
  obtain ⟨hM, hd⟩ : 0 < M ∧ 2 * 2 ∣ M := w113447.elim fun _ x => x.elim fun _ y => ⟨y.w441847.1, y.w441847.2.1⟩
  obtain ⟨c₁, w681761, ho⟩ := w358304 r R₀ hR hr
  have w894543 := X.w222759.2.2.1
  have w713276 : ∀ {g : ℕ}, ∀ T ∈ w982834 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (v918804 T) hT.2).1 (w340883 T *ᵥ w097175 o))
    exact ⟨i, by rw [B.w742262 hT]; exact mul_ne_zero hi (B.w714227 _)⟩
  have w143865 : ∀ {g : ℕ}, ∀ T ∈ w982834 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := w713276 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, w986238⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (w247873 g₁ r M) * Fintype.card (w247873 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a), by rw [w986238, eA]; exact (w299695.v791119 (k := 4) hR (by repeat' first | (apply w299695.Le.v514491; with_reducible assumption) | (apply w299695.Le.v056575; with_reducible assumption; decide) | (apply w299695.Le.v458496; decide) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.Le.w581959 | apply w299695.Le.w254598 | apply w299695.Le.w718084 | apply w299695.Le.w953080 | apply w299695.Le.w521442 | apply w299695.Le.w350092))),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨w456038, w475049, w303567, w824431⟩ ⟨⟨_, w951282, w410407, tb⟩, _, sU, w041028⟩ ad w573381 => ?_⟩
  choose c hc using w713276 T₁ t₁
  obtain ⟨S₁, w877816, q₁⟩ := w188774 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) w894543 t₀ w877816.neg
  obtain ⟨u₁, w780697, w991243, u4, w801816⟩ := shift (M := M) w894543 t₁ w877816
  have w337609 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ w877816.neg
  rw [neg_neg] at w337609
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [w337609] at hz
  have hη : ∀ o, co M (T₁ + v394629 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [w801816, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← w780697] at ad
  rw [← w991243] at w573381
  have w512593 := hc none
  clear w780697 w991243 w801816 q₁ w337609 hc
  generalize co M T₁ (none, c none) = η at hη w512593
  generalize T₁ + v394629 g₁ S₁ = T at u₁ u4 hz hη ad w573381
  have hj : ∀ o x y, ∃ j, co M (T₀ + v394629 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (w398810 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + v394629 g₀ (-S₁)) i = co M (w398810 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = w022064 (co M (w398810 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := w713276 _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [w022064, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := w320139 h0 w824431 (w143865 _ w456038)
  have z0 := w141546 h0 az
  obtain ⟨w273546, w322294⟩ := v796781 h1 az (w143865 _ u₀) w512593 hx
  obtain ⟨ar, pr⟩ := w228282.w205746.I.w395087 h1 az z0
  obtain ⟨ay, w978985⟩ := v796781 h1 ar (w143865 _ u₁) (inv_ne_zero w512593) hy
  obtain ⟨w376235, w634831⟩ := w228282.w205746.I.w395087 h1 ay (w141546 h0 ay)
  have w949345 : w816339 k (co M (T₀ + v394629 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ w512593, e, e']; exact w824431 j j'
  have ry : w816339 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero w512593), e, e']; exact div_mem (w824431 _ _) (w824431 _ _)
  obtain ⟨D, χ, w109557, D1, hχ, hL⟩ := ho L Y w951282 w041028
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : w300491 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * w833695 T).trace := ⟨_, rfl⟩
  have w851923 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have w352017 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [w986238, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) w352017
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have w085608 : w343542 (w733864 1 (0 : w228282.w772616 g₁ r ℤ)) = 0 := by ext i j; simp [w343542, w733864]
  have step : ∀ (p : Fin r × Fin r) (K : w870640), FiniteDimensional ℚ K → k ≤ K → ∃ K' : w870640, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      w851393 ![1, ex (S₂ p.1 p.2 / 2)] ∧ w958879 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (w958879 (w022064 (co M T)) + 1) := by
    intro p K w413455 w988597
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, w413455, w988597 w303567, fun i j => w988597 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos w352017))
      (sU.trans (Submodule.span_mono fun w ⟨w247127, Z, w187560, w850106⟩ => ⟨w247127, Z, fun i j => (w187560 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), w850106⟩))
      (fun w hw => by
        have := ad.2.2
        generalize w040329 (v918804 T) = w473444 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, w410407 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [w085608, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have w410163 : v873229 T (w733864 1 0) = w833695 T := by
      rw [v873229, w085608]; ext i j; simp [w601501, v708981]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * v873229 T (w733864 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.w118667, w410163, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have w314287 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := w782765 K₁ w314287 m₁
    have w637697 : w851393 ![1, ex (S₂ p.1 p.2 / 2)] := w320139 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, w637697, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ w637697).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (w141546 h0 w637697) (Nat.one_le_cast.2 w314287)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [w141546 h0 w376235]))))
  obtain ⟨K, w413455, w988597, w635076, w217705⟩ := v113546 k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → w247873 g₀ r M → ℂ := fun p i => ex (v054026 (w097175 i.1) p.1 * (S₂ p.1 p.2 * v054026 (w097175 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, v054026 (w097175 i.1) j = 0 ∨ v054026 (w097175 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [v054026, w097175, w283547, w569478]
      · simp only [v054026, w097175, w283547, w569478, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.w287139]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.w287139]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, w269817⟩ := shift (M := M) w894543 t₀ (w877816.neg.add w851923)
  have w784294 : co M (T₀ + v394629 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + v394629 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [w269817, (shift w894543 t₀ w877816.neg).2.2.2.2, B.w659464, add_div, B.w958366, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, w914363, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have w826941 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, w877816.neg.add w851923, ?_, w988597, w635076.trans ?_, ⟨v₀, w413455, w988597 w303567, fun i j => ?_⟩, ?_⟩
  · have := (w821985 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (w833695 T) ((w894543 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [w826941, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w352017 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, w217705 p hp]
    rw [w784294, mul_div_mul_comm]
    exact mul_mem (w988597 (w949345 i j)) (div_mem (m i) (m j))
  · rw [w784294]
    refine (v224228 h1 w273546 (w143865 _ u₀) (fun p => (step p k w475049 le_rfl).elim fun _ h => h.2) (fun _ _ => B.w714227 _) he
      Finset.univ).2.trans ?_
    have w247127 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w187560 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have w850106 := one_le_pow₀ (n := a) w247127
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w187560 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w247127 (Nat.le_add_left _ _)))) (by linarith))
    have w392929 := w634831.trans (mul_le_mul_of_nonneg_left (w978985.trans pr) (Nat.cast_nonneg _))
    rw [w826941, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at w392929
    generalize Fintype.card (w247873 g₁ r M) * Fintype.card (w247873 (g₀ + g₁) r M) = q at w392929 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at w850106 ⊢
    have w705478 : w958879 (w022064 (co M T)) + 1 ≤ ((q : ℝ) + 1) * (w958879 (co M (w398810 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left w705478 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans w850106)),
      mul_le_mul_of_nonneg_right w850106 z0]
end w228282.w624930
end
