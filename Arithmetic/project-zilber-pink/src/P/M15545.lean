import P.M42284
import P.M56439

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246 w228282.w642562
open w810138.w527224 (v574918 v657442 v458770 v229546 w911996 w977481 v785893 w385141)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma w460828 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {ω : ℂ} {n : ℕ} (w687516 : O.valuation (n : ℂ) = 1)
    (e : ω ^ n = 1) : σ ω = ω := w292825.w504587 h w687516 e
lemma w290336 {M : ℕ} (M0 : M ≠ 0) : w642562.w882505 M ^ (8 * M ^ 2) = 1 := by
  have := (w922891 (n := 8 * M ^ 2) (by positivity)).pow_eq_one
  rw [← this, w642562.w882505]; push_cast; rfl
lemma w499190 {M L : ℕ} (hM : 64 ∣ M) {O : ValuationSubring ℂ} (v1 : O.valuation (M * L : ℂ) = 1) : ∃ k, k ≠ 0 ∧ M = 4 * k ∧
    O.valuation 2 = 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation (L : ℂ) = 1 := by
  obtain ⟨w910977, w479769⟩ := w613763 O.valuation (w628849 _ M) (w628849 _ L) v1
  obtain ⟨k, hk⟩ : ∃ k, M = 4 * k := dvd_trans (by norm_num) hM
  exact ⟨k, by rintro rfl; simp [hk] at w910977, hk, (w613763 O.valuation (by simpa using w628849 O.valuation 2)
    (w628849 _ (2 * k)) (by rw [← w910977, hk]; congr 1; push_cast; ring)).1, w910977, w479769⟩
lemma w957844 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {L : ℕ} (v2 : O.valuation 2 = 1)
    (w479769 : O.valuation (L : ℂ) = 1) : σ (w642562.w882505 L) = w642562.w882505 L ∧ σ (w977481 (2 * L) 1) = w977481 (2 * L) 1 := by
  have k : ∀ L : ℕ, O.valuation (L : ℂ) = 1 → σ (w642562.w882505 L) = w642562.w882505 L := fun L w479769 =>
    w460828 h (by push_cast; rw [show (8 : ℂ) = 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, v2, w479769]; simp)
      (w290336 (by rintro rfl; simp at w479769))
  refine ⟨k L w479769, ?_⟩
  have := k (2 * L) (by push_cast; rw [map_mul, v2, w479769, one_mul])
  simpa only [w642562.w882505, w977481, Int.cast_one] using this
lemma w818879 {G L : ℕ} {𝔥 w643958 : Lie G} {u u' : v460876 G ℤ} (c : w217070 L u u') (h : w661643 L 𝔥 w643958 u) : w661643 L 𝔥 w643958 u' := by
  simp only [w661643, w721594, map_mul] at *
  rwa [← c]
lemma w529296 {G L : ℕ} {𝔥 : Lie G} {u : v460876 G ℤ} (h : w661643 L 𝔥 𝔥 u) (n : ℕ) : w661643 L 𝔥 𝔥 (u ^ n) := by
  induction n with
  | zero => exact fun A hA => ⟨A, hA, by simp [w721594]⟩
  | succ n ih =>
    intro A hA
    obtain ⟨B, hB, e⟩ := h A hA
    obtain ⟨C, hC, e'⟩ := ih B hB
    refine ⟨C, hC, ?_⟩
    simp only [w721594, map_mul, pow_succ] at *
    rw [mul_assoc, e, ← mul_assoc, e', mul_assoc]
lemma w960752 {M : ℕ} {c₀ : w529675 g M} {T : w300491 (g + r)} {O : ValuationSubring ℂ} {U : Finset (w247873 g r M)} (hU : w161086 U)
    {x : w247873 g r M → ℂ} {χ : ℂ} (e : χ * ∏ c ∈ U, x c = 1) (hχ : χ ∈ O) (hx : ∀ c, x c ∈ O)
    (ex : ∀ c, x c = w554841 c₀ T c) : w161820 c₀ T O := by
  classical
  refine ⟨fun c => by have := hx c; rwa [ex] at this, U, hU, fun c hc => ?_⟩
  rw [← Finset.mul_prod_erase U x hc, mul_left_comm] at e
  have := (w613763 O.valuation ((O.valuation_le_one_iff _).2 (hx c)) ((O.valuation_le_one_iff _).2
    (mul_mem hχ (prod_mem fun c _ => hx c))) (by rw [e, map_one])).1
  rwa [ex] at this

theorem w903992 (sys : w055004) (w606828 : w785727) (act : w360912) (w133764 : w460226) : w550070 := by
  rintro g r M m lw I c₀ ⟨U, c₁⟩ T T' S C X 𝔲 L O σ ⟨hT, hT', n0, -, w112077, rat⟩ ⟨w224524, w739915, w477335, -⟩ alg w419095 hL v1 hS w711549 hσ
    γ st ⟨k', hk'⟩
  obtain ⟨k, w450000, hk, v2, w910977, w479769⟩ := w499190 lw.1 v1
  have w763331 := hL.pos
  have G := w960752 w224524 w739915 (hS _) (fun c => hS _) fun c => (rat c).1
  have G' := w960752 w224524 w477335 (hS _) (fun c => hS _) fun c => (rat c).2
  obtain ⟨u, mk, e, he⟩ := w606828 g r M lw σ c₀ T hT T' hT' n0 (w957844 w711549 v2 w910977).1 fun c => by
    rw [← (rat c).1, ← (rat c).2, hσ]
  have w066048 : 0 < 32 * L ^ 2 := by positivity
  obtain ⟨pm, hu⟩ := he L _ w066048 dvd_rfl
  have w569478 : O.valuation (w642562.w882505 M) = 1 := w725485 _ (by rw [hk]; positivity) (w290336 (by omega))
  have z0 : w642562.w882505 M ≠ 0 := fun c => by simp [c] at w569478
  have := (w796695 sys g r M L c₀ lw.1 hL T' hT' (w642562.w882505 M ^ e / w642562.w882505 M ^ k') O γ.1 _ v1 (by simp [w569478]) G'
    ((act g r M lw c₀ γ st.1 fun i j => dvd_trans (by norm_num) (st.2 i j)).2.1 L) (pm (w957844 w711549 v2 w479769).2)
    fun x hx => by
      have h1 := hk' x hx
      have h2 := w711549 _ (w187902 sys hT n0 hk w450000 (fun c => by have := alg (I.u c); rwa [(rat c).1] at this) w763331.ne' x)
        ((O.valuation_le_one_iff _).1 (w129288 sys hT hk w450000 v2 G w763331.ne' x).1)
      have h3 := O.valuation.map_add_lt h2 h1
      rw [hu, w112077, sub_add_sub_cancel] at h3
      rwa [Valuation.map_sub_swap, show w642562.w882505 M ^ e / w642562.w882505 M ^ k' * w204465 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
        w204465 L c₀ T' (γ.1 *ᵥ x) = (w642562.w882505 M ^ e * w204465 L c₀ T' (u (32 * L ^ 2) *ᵥ x) -
          w642562.w882505 M ^ k' * w204465 L c₀ T' (γ.1 *ᵥ x)) / w642562.w882505 M ^ k' by field_simp, map_div₀, map_pow, w569478, one_pow, div_one]).1
  exact w818879 (w721594.2 ((w721594.1 (mk.w555095 L _ w066048 ⟨32 * L, by ring⟩)).trans (w721594.1 this).symm))
    ((w133764 g r σ T T' u 𝔲 mk w419095).2 L w763331)

lemma w338604 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {l : ℕ} (lp : l.Prime)
    (w161593 : O.valuation (l : ℂ) = 1) {t U ω : ℂ} {i n D f : ℕ} {q c : ℤ} (t0 : t ≠ 0) (ta : IsAlgebraic ℚ t)
    (w674619 : IsAlgebraic ℚ U) (hω : ω ^ l ^ (f + 1) = 1) (hi : (ω ^ i) ^ l ^ f ≠ 1) (ht : σ t = ω ^ i * t)
    (hU : σ^[n] U = ω ^ q * U) (w109557 : 0 < D) (w573381 : O.valuation U ^ D = O.valuation t ^ c) :
    ∃ b s : ℤ, ¬ (l : ℤ) ∣ s ∧ s * (i * n * c - D * q) = D * l ^ (f + 1) * b := by
  have := Fact.mk lp
  obtain ⟨e, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd w109557.ne' l lp.ne_one
  have w855738 : 0 < l ^ e := pow_pos lp.pos e
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t w855738
  have w575353 : ρ ≠ 0 := by rintro rfl; exact t0 (zero_pow w855738.ne')
  obtain ⟨μ, hμ⟩ : ∃ μ, σ ρ = μ * ρ := ⟨σ ρ / ρ, (div_mul_cancel₀ _ w575353).symm⟩
  have m1 : μ ^ l ^ e = ω ^ i := mul_right_cancel₀ t0 (by rw [← ht, map_pow, hμ, mul_pow])
  have w066881 : μ ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul, m1, pow_right_comm, hω, one_pow]
  have w894543 : ω ^ l ^ (e + f + 1) = 1 := by rw [add_assoc, pow_add, pow_mul', hω, one_pow]
  have w310890 : μ ≠ 0 := by rintro rfl; simp [lp.ne_zero] at w066881
  have w341183 : O.valuation ((l ^ (e + f + 1) : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, w161593, one_pow]
  have v1 : O.valuation (U ^ s / ρ ^ c) = 1 := by
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 (zpow_ne_zero _ w575353)),
      ← pow_left_inj₀ zero_le' zero_le' w855738.ne', map_pow, map_zpow₀, ← pow_mul, mul_comm, w573381, map_pow,
      ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]
  have al : IsAlgebraic ℚ (U ^ s / ρ ^ c) := mem_algebraicClosure_iff.1 (div_mem
    (mem_algebraicClosure_iff.2 (w674619.pow s)) (zpow_mem (mem_algebraicClosure_iff.2 (ta.of_pow w855738)) c))
  have w674330 := (w292825.w790258 h al ((O.valuation_le_one_iff _).1 v1.le) n).2
  have hm : σ^[n] (U ^ s / ρ ^ c) = σ^[n] U ^ s / σ^[n] ρ ^ c := by
    clear hU w674330
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_div₀, map_zpow₀, map_pow]
  rw [hm, hU, w292825.w580361 (w460828 h w341183 w066881) hμ, mul_pow, mul_zpow, mul_div_mul_comm, ← sub_one_mul, map_mul, v1,
    mul_one] at w674330
  have zp : ∀ (x : ℂ) (N : ℕ) (a : ℤ), x ^ N = 1 → (x ^ a) ^ N = 1 := fun x N a e => by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
  have w399631 := w233758 O.valuation w341183 (by
    rw [div_pow, pow_right_comm, zp _ _ q w894543, zp _ _ c (by rw [pow_right_comm, w066881, one_pow]), one_pow, div_one]) w674330
  rw [div_eq_one_iff_eq (zpow_ne_zero _ (pow_ne_zero _ w310890))] at w399631
  have pr : IsPrimitiveRoot μ (l ^ (e + f + 1)) :=
    orderOf_eq_prime_pow (by rwa [pow_add, pow_mul, m1]) w066881 ▸ IsPrimitiveRoot.orderOf μ
  obtain ⟨b, hb⟩ := (pr.zpow_eq_one_iff_dvd (i * n * c - (l ^ e * s : ℕ) * q)).1 (by
    rw [zpow_sub₀ w310890, div_eq_one_iff_eq (zpow_ne_zero _ w310890)]
    calc _ = ((μ ^ n) ^ c) ^ i := by simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = (ω ^ i) ^ (s * q) := by rw [← w399631]; simp only [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      _ = _ := by rw [← m1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; push_cast; ring)
  exact ⟨b, s, fun d => hs (Int.natCast_dvd_natCast.1 d), by rw [hb]; push_cast; ring⟩

lemma w805690 {G l m : ℕ} {h : v460876 G ℤ} (c : w217070 l (h ^ (m * l)) 1) (n : ℕ) : w217070 (l ^ n) (h ^ (m * l ^ n)) 1 := by
  have w721243 : ∀ (q : ℤ) (X : v460876 G ℤ) (k : ℕ), ∃ Y : v460876 G ℤ, (1 + q • X) ^ k = 1 + (k * q) • X + (q * q) • Y :=
    fun q X k => by
      induction k with
      | zero => exact ⟨0, by rw [pow_zero]; module⟩
      | succ k ih =>
        obtain ⟨Y, hY⟩ := ih
        refine ⟨Y + (k : ℤ) • (X * X) + q • (Y * X), ?_⟩
        simp only [pow_succ, hY, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
  rcases n with _ | n
  · exact fun i j => by simp
  induction n with
  | zero => simpa using c
  | succ n ih =>
    obtain ⟨X, hX⟩ := w343131.1 ih
    obtain ⟨Y, hY⟩ := w721243 ((l ^ (n + 1) : ℕ) : ℤ) X l
    refine w343131.2 ⟨X + ((l : ℤ) ^ n) • Y, ?_⟩
    rw [pow_succ l (n + 1), ← mul_assoc, pow_mul, hX, hY]
    module
lemma w930795 {L : ℕ} {a : v460876 (g + r) ℤ} (h : v139598 L a) (n : ℕ) : (∀ x, wt (a ^ n *ᵥ x) = wt x) ∧
    (∀ x i, (16 : ℤ) ∣ pp (a ^ n *ᵥ x - x) i) ∧
    ∀ j, ∃ z : v574918 (g + r), a ^ n *ᵥ low ℤ g j - low ℤ g j = ((32 * L ^ 2 : ℕ) : ℤ) • z := by
  induction n with
  | zero => exact ⟨by simp, by simp, fun j => ⟨0, by simp⟩⟩
  | succ n ih =>
    simp only [pow_succ' a, ← mulVec_mulVec]
    refine ⟨fun x => by rw [w077370 h, ih.1], fun x i => ?_, fun j => ?_⟩
    · have := dvd_add (w252406 h (a ^ n *ᵥ x) i) (ih.2.1 x i)
      rwa [← Pi.add_apply, ← map_add, sub_add_sub_cancel] at this
    · obtain ⟨z, hz⟩ := ih.2.2 j
      obtain ⟨z', hz'⟩ := w673965 (w054267 h j)
      exact ⟨a *ᵥ z + z', by rw [eq_add_of_sub_eq hz, mulVec_add, mulVec_smul, add_sub_assoc, hz', smul_add]⟩
lemma w475960 {G : ℕ} (k : ℤ) (A : v460876 G ℤ) : v886128 (k • A) = (k : ℚ) • v886128 A := by
  ext i j; simp only [v886128, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
lemma w415556 {G : ℕ} (A B : v460876 G ℤ) : v886128 (A + B) = v886128 A + v886128 B := by
  ext i j; simp only [v886128, map_apply, Matrix.add_apply, Int.cast_add]
lemma w730469 {G L : ℕ} (w763331 : L ≠ 0) {𝔥 : Lie G} {N : v460876 G ℤ} (h : w661643 (L ^ 2) 𝔥 𝔥 (1 + (L : ℤ) • N)) (k : ℤ) :
    w761908 L 𝔥 (k • N) := fun A hA => by
  obtain ⟨B, hB, e⟩ := h A hA
  obtain ⟨Z, w512847⟩ := w343131.1 e
  obtain ⟨C, hC⟩ : ∃ C, C = N * A - B * N - (L : ℤ) • Z := ⟨_, rfl⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at w512847
  have eB : B = A + (L : ℤ) • C := by rw [hC]; linear_combination (norm := module) (-1 : ℤ) • w512847
  have w922812 : v886128 C ∈ 𝔥 := by
    have := 𝔥.smul_mem (L : ℚ)⁻¹ (sub_mem hB hA)
    rwa [eB, w415556, w475960, add_sub_cancel_left, Int.cast_natCast, inv_smul_smul₀ (by exact_mod_cast w763331)] at this
  refine ⟨k • C, w475960 k C ▸ 𝔥.smul_mem _ w922812, w343131.2 ⟨k • (C * N + Z), ?_⟩⟩
  have : B * N = A * N + (L : ℤ) • (C * N) := by rw [← smul_mul_assoc, ← add_mul, ← eB]
  rw [this] at hC
  rw [smul_mul_assoc, mul_smul_comm]
  linear_combination (norm := module) (-k) • hC

theorem w678089 (sys : w055004) (w606828 : w785727) (w133764 : w460226) (aut : F.w781405) : w903031 := by
  rintro g r M lw c₀ T k _ y 𝔲 l n a₁ O z π ⟨hT, w655519, hy⟩ n0 w419095 lp lt v1 w328418 w837908 w641158 w382937 w569478 la
  obtain ⟨κ, w269957, hκ, v2, w910977, w161593⟩ := w499190 lw.1 v1
  have w702372 := lp.pos
  have rk : ∀ c, w554841 c₀ T c ∈ k := fun c => by have := (y (c, (none, c₀))).2; rwa [hy] at this
  have lo : Odd (l ^ n) := (lp.odd_of_ne_two (by omega)).pow
  have w479769 : O.valuation ((l ^ n : ℕ) : ℂ) = 1 := by rw [Nat.cast_pow, map_pow, w161593, one_pow]
  have w073250 : ∀ s : ℤ, ¬ (l : ℤ) ∣ s → IsCoprime s ((l ^ n : ℕ) : ℤ) := fun s hs => by
    rw [Nat.cast_pow]; exact ((Nat.prime_iff_prime_int.1 lp).irreducible.coprime_iff_not_dvd.2 hs).symm.pow_right
  have p1 : 0 < l ^ (n + 1) := pow_pos w702372 _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π p1
  have t0 : t ≠ 0 := by rintro rfl; exact w837908 (zero_pow p1.ne')
  have ta := (w351632 k w328418).of_pow p1
  obtain ⟨q, q0, w972854⟩ := w582881 O (w351632 k w328418) w837908 w641158
  obtain ⟨σ, fx, w711549, ne⟩ := w420516 k (w329596 aut) O q0 w972854 (ta.pow (l ^ n)) fun b hb e => by
    rw [pow_succ, pow_mul, map_pow] at w641158 w382937
    have w326395 := (pow_lt_one_iff_of_nonneg zero_le' w702372.ne').1 w641158
    exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ t0))) w326395
      lp.one_lt).not_ge (e.symm.le.trans (w382937 b hb (e.trans_lt w326395)))
  have pr := w922891 p1.ne'
  have : NeZero (l ^ (n + 1)) := ⟨p1.ne'⟩
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by rw [div_pow, ← map_pow, fx _ w328418, div_self w837908])
  have hi1 : (ex (1 / (l ^ (n + 1) : ℕ)) ^ i) ^ l ^ n ≠ 1 := fun e => ne (by
    rwa [hi, div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ t0)] at e)
  have li : ¬ l ∣ i := by
    rintro ⟨j, rfl⟩
    exact hi1 (by rw [← pow_mul, mul_right_comm, ← pow_succ', pow_mul, pr.pow_eq_one, one_pow])
  have om : ex (1 / (l ^ n : ℕ)) = ex (1 / (l ^ (n + 1) : ℕ)) ^ (l : ℤ) := by
    have : (l : ℂ) ≠ 0 := by exact_mod_cast w702372.ne'
    rw [← w158689]; congr 1; push_cast; field_simp; ring
  obtain ⟨u, mk, e, he⟩ := w606828 g r M lw σ c₀ T hT T hT n0 (fx _ w655519) fun c => fx _ (rk c)
  have w780557 : ∀ N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∃ m, ¬ l ∣ m ∧ w217070 (l ^ n) (u N ^ (m * l ^ n)) 1 := fun N w314287 d => by
    obtain ⟨h', w399631⟩ := w921945 (N := l) fun i j => dvd_trans ⟨32 * l, by push_cast; ring⟩
      (((he l N w314287 d).1 (w957844 w711549 v2 w161593).2).2.1 i j)
    rw [w721594, map_mul, map_one] at w399631
    obtain ⟨m, lm, hm⟩ := w292825.w128906 lp (by simp; omega) (IsUnit.of_mul_eq_one _ w399631)
    exact ⟨m, lm, w805690 (by rw [w721594, map_pow, hm, map_one]) n⟩
  have eL : (l : ℤ) ^ (n + 1) = (l ^ n : ℕ) * l := by push_cast; ring
  have ha := fun x => w187902 sys hT n0 hκ w269957 (fun c => w351632 k (rk c)) lo.pos.ne' x
  have tm := fun (U : ℂ) (ν D : ℕ) (q c : ℤ) w674619 => w338604 (U := U) (n := ν) (D := D) (q := q) (c := c) w711549 lp w161593 t0 ta w674619
    pr.pow_eq_one hi1 (by rw [hi, div_mul_cancel₀ _ t0])
  rw [map_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul, Nat.cast_pow, eL] at w569478
  rw [eL] at tm
  generalize ex (1 / (l ^ (n + 1) : ℕ)) = ω at tm om
  generalize l ^ n = L at lo w479769 w073250 om w780557 ha tm w569478 ⊢
  have w763331 := lo.pos
  have w750660 : (L : ℤ) ≠ 0 := by omega
  have w066048 : 0 < 32 * L ^ 2 * l ^ 2 := by positivity
  obtain ⟨m, lm, hm⟩ := w780557 _ w066048 ⟨L ^ 2, by ring⟩
  obtain ⟨pm, hu⟩ := he L _ w066048 (Dvd.intro _ rfl)
  replace pm := pm (w957844 w711549 v2 w479769).2
  have cr := w529296 (w818879 (mk.w555095 (L ^ 2) _ w066048 ⟨32 * l ^ 2, by ring⟩)
    ((w133764 g r σ T T u 𝔲 mk w419095).2 _ (by positivity))) (m * L)
  generalize u (32 * L ^ 2 * l ^ 2) = h at hm pm hu cr
  obtain ⟨N, hN⟩ := w343131.1 hm
  obtain ⟨w247127, w187560, w850106⟩ := w930795 pm (m * L)
  obtain ⟨Z, w512847⟩ := w343131.1 (w292825.w568830 pm.2.1 (m * L))
  have it : ∀ ν x, σ^[ν] (w204465 L c₀ T x ^ (8 * M ^ 2)) = w204465 L c₀ T (h ^ ν *ᵥ x) ^ (8 * M ^ 2) := fun ν x => by
    induction ν with
    | zero => simp
    | succ ν ih =>
      rw [Function.iterate_succ_apply', ih, map_pow, hu, mul_pow, pow_right_comm, w290336 (by omega), one_pow, one_mul,
        mulVec_mulVec, ← pow_succ']
  have e1 : ∀ x, h ^ (m * L) *ᵥ x = x + (L : ℤ) • N *ᵥ x := fun x => by rw [hN, add_mulVec, one_mulVec, smul_mulVec]
  simp only [e1, add_sub_cancel_left] at w247127 w187560 w850106
  rw [hN] at cr w512847
  refine ⟨(64 * κ ^ 2 : ℤ) • N, (i * m * (8 * M ^ 2) * a₁ : ℕ), w073250 _ fun c => ?_, ⟨fun a b => ?_, fun j a => ?_⟩,
    w730469 w763331.ne' cr _, fun a η D j ⟨w109557, w573381⟩ => ?_⟩
  · have w234606 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd (by omega) e; omega
    have w412565 : ¬ l ∣ 8 := fun e => w234606 (e.trans (Dvd.dvd.trans (by norm_num) lw.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (lp.not_dvd_mul li lm)
      (lp.not_dvd_mul w412565 fun e => w234606 (lp.dvd_of_dvd_pow e))) la (Int.natCast_dvd_natCast.1 c)
  · simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm] at w512847
    have : Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N = (L : ℤ) • ((32 : ℤ) • Z - Nᵀ * J (Fin (g + r)) ℤ * N) :=
      smul_right_injective _ w750660 (by beta_reduce; linear_combination (norm := module) w512847)
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨w, hw⟩ := w850106 j
    have : N *ᵥ low ℤ g j = (L : ℤ) • (32 : ℤ) • w :=
      smul_right_injective _ w750660 (by beta_reduce; linear_combination (norm := module) hw)
    rw [smul_mulVec, this, smul_comm]
    exact Dvd.intro _ rfl
  · obtain ⟨x, hx⟩ : ∃ x, x = (4 : ℤ) • a + (2 * L : ℤ) • v504839 η := ⟨_, rfl⟩
    rw [← hx] at w573381
    have S := (w962776 sys w763331.ne' hT n0).1
    have w349820 : IsCoprime (16 : ℤ) L := by
      obtain ⟨k, hk⟩ := lo
      simpa using (show IsCoprime (2 : ℤ) L from ⟨-k, 1, by rw [hk]; push_cast; ring⟩).pow_left (m := 4)
    obtain ⟨w, hw⟩ : ∃ w, pp (N *ᵥ x) = (16 : ℤ) • w := w673965 fun i => w349820.dvd_of_dvd_mul_left (by
      have := w187560 x i
      rwa [map_smul] at this)
    obtain ⟨b, s, hs, e⟩ := tm (w204465 L c₀ T x ^ (8 * M ^ 2)) (m * L) D (l * (4 * κ ^ 2 * v657442 (N *ᵥ x) x))
      (L * l * a₁ * j * (8 * M ^ 2 : ℕ)) ((ha x).pow _) (by
        rw [it, e1, S.v233583 x ((2 : ℤ) • w) (by rw [map_smul, hw]; module) (by simpa only [map_add, add_eq_left] using w247127 x),
          mul_pow, _root_.zpow_mul, ← om, ← w426300 w763331.ne', ← w348825 S.pure, w404260]
        congr 2; rw [hκ]; push_cast; ring) w109557 (by
        rw [map_pow, pow_right_comm, w573381, w569478, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc _ j])
    refine ⟨b + s * (4 * κ ^ 2 * (8 * v657442 (N *ᵥ a) (v504839 η) + 8 * v657442 (N *ᵥ v504839 η) a + 4 * L * v657442 (N *ᵥ v504839 η) (v504839 η))), s,
      w073250 s hs, mul_left_cancel₀ (by omega : (l : ℤ) ≠ 0) ?_⟩
    simp only [hx, mulVec_add, mulVec_smul, smul_mulVec, w549792, w142327, w404260, w732171] at e ⊢
    push_cast at e ⊢
    linear_combination e

end w228282.w557246
