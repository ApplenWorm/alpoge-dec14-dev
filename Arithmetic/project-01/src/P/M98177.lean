import P.M40825
import P.M30560
import P.M96786
import P.M11113
set_option autoImplicit false

noncomputable section
namespace w249175.P.w238803
open w217432 v790910 w242173.K w123946 w892023 w357067 w357067.w664428 Module Matrix
variable {K M : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g l h : ℕ}

theorem w857491 (hε : ∀ t, e (ε t) = ex t) (t : ℚ) (n : ℕ) : ε (n * t) = ε t ^ n := e.injective (by
  rw [map_pow, hε, hε, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring)

theorem w397363 [NumberField K] (hε : ∀ t, e (ε t) = ex t) (d : v790910.dim A = g) {n : ℕ} (n0 : n ≠ 0) : ∃ (k : w870640) (_ : NumberField k) (le : K ≤ k),
    finrank ℚ k ≤ (8 ^ (2 * g)).factorial * (finrank ℚ K * (16 * n)) ∧ (∀ γ : v419327 k, w357067.w664428.w409063 A ε (w217432.v163401 le γ)) ∧ ε (1 / n) ∈ k ∧
      ∀ γ : v419327 K, (∀ P : v790910.w207321 A, 8 • P = 0 → γ • P = P) → (∀ ζ : w340002, ζ ^ (16 * n) = 1 → γ.1 ζ = ζ) → ∀ y ∈ k, γ.1 y = y := by
  have n1 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n0
  have one : ε (1 / (8 * n)) ^ (16 * n) = 1 := by
    rw [← w857491 hε, show ((16 * n : ℕ) : ℚ) * (1 / (8 * n)) = 2 by push_cast; field_simp; norm_num]
    refine e.injective ?_
    rw [hε, map_one, ex, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring
  obtain ⟨K₁, _, le₁, hζ, w273849, w816915⟩ := w814108.w512005 (K := K) (mul_ne_zero (by norm_num) n0) one
  have w376869 : 8 ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 A w376869
  obtain ⟨K₂, i, le₂, w468718, w660804⟩ := w814108.w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 A)).comp (w217432.v163401 le₁)) fin (d ▸ (w123946.v490912 _ A _ w376869).2.le)
    ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  have w844132 : ε (1 / 8) ∈ K₂ := by
    rw [show (1 / 8 : ℚ) = n * (1 / (8 * n)) by field_simp, w857491 hε]
    exact pow_mem (le₂ hζ) n
  have w544947 : ε (1 / n) ∈ K₂ := by
    rw [show (1 / n : ℚ) = (8 : ℕ) * (1 / (8 * n)) by push_cast; field_simp, w857491 hε]
    exact pow_mem (le₂ hζ) 8
  exact ⟨K₂, i, le₁.trans le₂, w468718.trans (Nat.mul_le_mul_left _ w273849), fun γ => ⟨(w660804 (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ w844132⟩, w544947,
    fun γ a b => (w660804 ⟨γ.1, w816915 γ (b _ one)⟩).2 a⟩

theorem w499190 {X : _root_.w357067.Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {W : Matrix (Fin h) (Fin h) ℂ}
    {φ : Fin 8 → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)} (z : w265173 X π W φ l) {k : w870640} [NumberField k] (le : K ≤ k)
    (H : ∀ (γ : v419327 k) a, ∃ a', (∀ i, w217432.v163401 le γ • π (φ i a) = π (φ i a')) ∧ (a ∈ w123946.w829584 _ → a' ∈ w123946.w829584 _)) {N : ℕ} (w314287 : N ≠ 0) :
    ∃ (k' : w870640) (_ : NumberField k') (le' : k ≤ k'), finrank ℚ k' ≤ (N ^ (2 * h)).factorial * finrank ℚ k ∧
      (∀ (γ : v419327 k') a a', N • a ∈ w123946.w829584 _ → (∀ i, w217432.v163401 (le.trans le') γ • π (φ i a) = π (φ i a')) → a' - a ∈ w123946.w829584 _) ∧
      ∀ (γ : v419327 k) (p : ℕ), p.Prime → ¬ p ∣ N → (∀ (n : ℕ) (P : v790910.w207321 A), ¬ p ∣ n → n • P = 0 → w217432.v163401 le γ • P = P) → ∀ y ∈ k', γ.1 y = y := by
  obtain ⟨w, hw⟩ := w056137.v089970 ((DistribMulAction.toAddMonoidEnd (v419327 K) (Fin 8 → v790910.w207321 A)).comp (w217432.v163401 le))
    (AddMonoidHom.mk' (fun a i => π (φ i a)) fun a b => funext fun i => by rw [map_add, map_add]; rfl) (w123946.w829584 _)
    (fun a o => z.low a fun i => congrFun o i) fun γ a => (H γ a).imp fun a' q => ⟨funext q.1, q.2⟩
  have fin := w209888.w115726 w123946.v490912 A (mul_ne_zero z.iso.ne w314287)
  have kill : ∀ a, N • a ∈ w123946.w829584 _ → ∀ i, (l * N) • π (φ i a) = 0 := fun a m i => by
    have := z.up _ m i
    rwa [map_nsmul, map_nsmul, map_nsmul, ← mul_smul] at this
  obtain ⟨S, hS⟩ := w209888.w962414 (X := A) (s := {P | (l * N) • P = 0}) fin
  obtain ⟨k', i, le', deg, fx⟩ := w814108.w235671 w (w634685 w314287).1 (w634685 w314287).2 ⟨S, fun γ f y o => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hw γ a a (funext fun i => hS (w217432.v163401 le γ) f (π (φ i a)) (kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))⟩
  refine ⟨k', i, le', deg, fun γ a a' m q => QuotientAddGroup.eq_iff_sub_mem.1 ?_, fun γ p hp n f => (fx γ).2 fun y o => ?_⟩
  · exact (hw (w217432.v163401 le' γ) a a' (funext q)).symm.trans ((fx (w217432.v163401 le' γ)).1 γ.2 a ((QuotientAddGroup.eq_zero_iff (N • a)).2 m))
  · obtain ⟨r, l', d, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p hp.ne_one
    obtain ⟨t, ht⟩ := w998248.w073250 hp n r o
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    have u : w γ (p ^ r • (a : w811617 (Fin h) ⧸ w123946.w829584 (Fin h))) = p ^ r • (a : w811617 (Fin h) ⧸ w123946.w829584 (Fin h)) := hw γ (p ^ r • a) (p ^ r • a) (funext fun i =>
      f (l' * N) (π (φ i (p ^ r • a))) (fun v => ((Nat.Prime.dvd_mul hp).1 v).elim d n) (by
        rw [map_nsmul, map_nsmul, ← mul_smul, show l' * N * p ^ r = l * N by rw [q]; ring]
        exact kill a ((QuotientAddGroup.eq_zero_iff (N • a)).1 o) i))
    exact (congrArg (w γ) ht).symm.trans ((map_zsmul (w γ) t _).trans ((congrArg (t • ·) u).trans ht))

theorem w814753 {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r m : ℕ} {E : ℚ → k} {θ : w811617 n → k} (T : w702885 r E θ) (m0 : m ≠ 0) {U : w811617 n →ₗ[ℚ] w811617 n}
    (f : ∀ a, (32 * m ^ 2) • a ∈ w123946.w829584 n → U a - a ∈ w123946.w829584 n) (b : w529675 n m) : θ (U (w837989 b)) = θ (w837989 b) := by
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
  obtain ⟨a, ha⟩ : ∃ a : w811617 n, 2 • m • a = w837989 b := ⟨(2 * m : ℚ)⁻¹ • w837989 b, by
    rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_two, mul_inv_cancel₀ (mul_ne_zero two_ne_zero m1), one_smul]⟩
  have pm := w938414.w454351 m0 b
  have lm := f a (by
    rw [show 32 * m ^ 2 = 16 * (m * (2 * m)) by ring, mul_smul, mul_smul, mul_smul, ha]
    exact nsmul_mem pm 16)
  obtain ⟨z, hz⟩ := w938414.w361309 (w938414.v509008.1 (nsmul_mem lm m)).1 (w938414.v509008.1 (nsmul_mem lm m)).2
  obtain ⟨y, hy⟩ := w938414.w622947 pm lm
  have q : U (w837989 b) = w837989 b + 2 • m • (U a - a) := by rw [smul_sub, smul_sub, ha, ← map_nsmul, ← map_nsmul, ha, add_sub_cancel]
  have s : w419095 (w837989 b) (m • (U a - a)) = y := by
    rw [← hy]
    simp only [w136695.w584172, map_nsmul, LinearMap.smul_apply]
  rw [q, T.w443008 _ _ (nsmul_mem (nsmul_mem lm m) 2), w789025.ev T (t := 0) (2 * z + y) ?_, w136695.w265309 T, one_mul]
  generalize m • (U a - a) = v at hz s
  simp only [w136695.w584172, map_nsmul, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul] at s ⊢
  push_cast
  linear_combination 4 * hz + 2 * s
end w249175.P.w238803

open w217432 Module w123946 in
theorem w249175.P.w317480 (t : w249175.w573538) (w090126 : w249175.w255795) (w774495 : w249175.w370870) (sh : w439130.w611278.Dual.w159686) : w249175.w422593 := by
  intro K _ A m c
  have e : w249175.Q →+* ℂ := (IsAlgClosed.lift : w249175.Q →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨y, Ω, j, Λ, u, em⟩ := w090126 K A m c e
  obtain ⟨M, i, X, π, rfl, b, w464246⟩ := w774495 K (w249175.w691979 A) e ε _ Ω j hε em.tr
  obtain ⟨W, φ, l, z, w384715, s⟩ := sh K M _ e ε _ X π b
  obtain ⟨κ, θ, w457948, lw⟩ := z.v008408
  have q := (w998248.w641148 A.dim _ _ (t.2.1 0 A.dim) rfl).trans (t.2.2.1 0 A.dim _ le_rfl)
  have v0 : w249175.v836415 (8 * A.dim) ≠ 0 := mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ w249175.v836415 (8 * A.dim) → ∀ a b, ¬ p ∣ 2 ^ a * w249175.v836415 (8 * A.dim) ^ b := fun p hp h => w998248.w837645 hp h
  replace q : ((32 * w249175.v836415 (8 * A.dim) ^ 2) ^ (2 * (8 * A.dim))).factorial * ((8 ^ (2 * A.dim)).factorial * (16 * w249175.v836415 (8 * A.dim) ^ 2)) ≤ w249175.w731930 1 A.dim := q
  generalize w249175.v836415 (8 * A.dim) = v at q v0 nd ⊢
  have w314287 : 32 * v ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 v0)
  obtain ⟨k, _, le, deg, fx, w022064, w601501⟩ := w238803.w397363 hε em.tr.dim (pow_ne_zero 2 v0)
  obtain ⟨k', _, le', w985445, fx', w286769⟩ := w238803.w499190 z le (fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w123946.w663529.w876982 a
    obtain ⟨U, ac, hU⟩ := lw _ (w384715 _ (fx γ)) N w314287
    exact ⟨U a, hU a hN, ac.1 a⟩) w314287
  have c0 : κ ≠ 0 := fun z => w457948.sg.w937067 (m := 4) (by decide) (by norm_num) (v382633 0) (funext fun b => by rw [w357067.w173335.w038077 w457948, z, zero_mul]; rfl)
  have T : w702885 2 ε θ := w702885.v074346 e.injective (RingHom.id _) c0 (by simpa only [w457948.ex, ← w457948.w456816] using w603196 w457948.sg two_ne_zero)
  have mem : ∀ b : w242173.K.w529675 (Fin (8 * A.dim)) v, ∃ x : k', algebraMap k' w249175.Q x = θ (w837989 b) := fun b =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k') (θ (w837989 b))).2 fun σ => by
      obtain ⟨U, ac, hU⟩ := lw _ (w384715 _ (fx (w249175.w670872 le' σ))) _ w314287
      exact (ac.2 _ (w938414.up ((dvd_pow_self v two_ne_zero).mul_left 32) (w938414.w454351 v0 b))).1.trans
        (w238803.w814753 T v0 (fun a o => fx' (w249175.w670872 le_rfl σ) a _ o (hU a o)) b)
  choose x hx using mem
  refine ⟨{ e := e, ε := ε, M := M, k := k', X := X, y := y, j := j, Λ := Λ, u := u, π := π, W := W, φ := φ, l := l, κ := κ,
            θ := θ, w086941 := i, emb := em, w464246 := w464246, un := z, w381272 := s, w457948 := w457948, le := le.trans le',
            fd := ⟨inferInstance, ?_⟩, fix := fun σ P o => (fx (w249175.w670872 le' σ)).1 P o, law := fun σ N w314287 => ?_ },
    ⟨W, e.comp (algebraMap k' w249175.Q), x, w457948.sg, ⟨⟨_, le' w022064⟩, (hε _).trans (by push_cast; rfl)⟩, κ, c0, funext fun b => ?_⟩, rfl, rfl,
    fun γ p hp n f g => w286769 ⟨γ.1, w601501 γ (fun P => f 8 P (by simpa using nd p hp n 3 0)) fun ζ => g _ ζ (nd p hp n 4 2)⟩ p hp (nd p hp n 5 2) f⟩
  · refine w985445.trans ((Nat.mul_le_mul_left _ deg).trans (le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ q)))
    rw [mul_comm _ (16 * v ^ 2), ← mul_assoc _ (16 * v ^ 2), ← mul_assoc]
  · obtain ⟨U, ac, hU⟩ := lw _ (w384715 _ (fx (w249175.w670872 le' σ))) (32 * N) (mul_ne_zero (by norm_num) w314287)
    exact ⟨U, ac, fun a o => fx' (w249175.w670872 le_rfl σ) a _ (w938414.up (dvd_mul_right 32 _) o) (hU a (w938414.up (dvd_mul_right 32 N) o)),
      fun a o => hU a (w938414.up (dvd_mul_left N 32) o)⟩
  · have r : w242173.K.v749107 b = v382633 (w837989 b) := by ext <;> simp [w242173.K.v749107, v382633, w837989]
    show w242173.K.w385834 W (w242173.K.v749107 b) = κ * e (algebraMap k' w249175.Q (x b))
    rw [r, w457948.w456816, hx]
