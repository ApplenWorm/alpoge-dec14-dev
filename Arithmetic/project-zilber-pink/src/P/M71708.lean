import P.M72565
set_option autoImplicit false
noncomputable section

namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w748115 v699051 w134706 v413262 v033979 v200799 w213904 w275580 w957857 w289150)
open w926680 (v468098)
open w926680.J (w484330)
variable {D₀ : w063846} {y₀ : w295602 D₀.n ℝ} {t₀ : Fin 2 → w427199 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : w911996}

theorem w115411 {N q a b ν L e : ℕ} (w314287 : 0 < N) (q0 : 0 < q) (a0 : 0 < a) (w095620 : 0 < ν) (h : ν ≤ ((q * N * a) ^ 2 * b) ^ e)
    (l : Real.log N ≤ L) : Real.log ((q * N * a : ℕ) * ν) ≤ (q + L + a + (2 * (q + L + a) + b) * e : ℕ) := by
  have k : ∀ m : ℕ, (m : ℝ) ≤ Real.exp 1 ^ m := fun m => by
    rw [Real.exp_one_pow]; exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have w456038 : ((q * N * a : ℕ) : ℝ) ≤ Real.exp 1 ^ (q + L + a) := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (k q) ((Real.le_exp_of_log_le l).trans_eq (Real.exp_one_pow L).symm) N.cast_nonneg
      (by positivity)) (k a) a.cast_nonneg (by positivity)
  rw [Real.log_le_iff_le_exp (by positivity), ← Real.exp_one_pow, pow_add, pow_mul, pow_add _ (2 * _), mul_comm 2, pow_mul]
  refine mul_le_mul w456038 ((Nat.cast_le.2 h).trans ?_) ν.cast_nonneg (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) w456038 2) (k b) b.cast_nonneg
    (by positivity)) e

theorem w374330 (w130284 : v783488.w832119) (w059037 : w363655) (w425014 : w275580 S) (hk : w957857) (w691979 : w569026.w799556) (w080424 : w569026.w557881) (cut : v468098 D₀ y₀ t₀) (w398963 : w106687 t₀ n w₀)
    (w113447 : w697402 t₀ n w₀ S C₀) : ∃ C, C₀ ≤ C ∧ ∀ s, w599178 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : w063846) p q, w691908 t₀ n D ι (s 0) t M → w161820 w₀ S C₀ D t M (s 0) w z → w691908 t₀ n D' ι' (s 0) t' M' →
      w161820 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → v699051 E → E.n = D.n → w748115 D' E p 1 (s 1) →
      (∀ w735378 y, w213904 E p t' w735378 → w662836 D' t' (s 11) y → w662836 E w735378 (s 12) (w039537 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', w599178 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ w134706 (s' 5) d ∧ ∀ η, E.v463352 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.w750543 j ∧
            v033979 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (w039537 (η * p) y)) z' := by
  obtain ⟨c₁, hk⟩ := hk n
  obtain ⟨c₂, _, -, w691979⟩ := w691979 D₀ y₀ t₀ cut n
  obtain ⟨c₃, w080424⟩ := w080424 n
  obtain ⟨C₁, w398963⟩ := w398963
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by omega, ?_⟩
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 w392112 en bp up q0 lq
  obtain ⟨-, w807418, w269210, -, -, -, w234606, ln⟩ := a
  obtain ⟨w609189, w573091, w007634, ex', w487082, -, w872806, -⟩ := a'
  have := Q.v153197 0 1
  have := Q.v153197 1 2
  have := Q.v153197 2 3
  have := Q.v153197 3 4
  have := Q.v153197 4 5
  have := Q.v153197 5 6
  have := Q.v153197 6 7
  have := Q.v153197 7 12
  have := Q.v153197 12 18
  have := Q.v153197 18 21
  have := Q.v153197 21 23
  have := Q.v153197 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨w735378, w274113⟩ := w569026.w708367.w287569 D' E p 1 (s 1) t' w609189 w392112 bp fun i => (ex' i).2
  have w712124 : w691908 t₀ n E (p * ι') (s 1) w735378 3 := ⟨w392112, en.trans_le w807418, w651009 (w308493 w609189 w007634 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (w274113 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (w274113 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨w278660, w277091, w111714, -, w662950, w269027⟩ := w113447 E _ _ _ _ w712124
  obtain ⟨w038366, ⟨w463668, lE, LE⟩, pE⟩ := w269027 _ (Q.v156606 1).w807418 le_rfl
  obtain ⟨w121947, ⟨β, lam, w544176⟩, -⟩ := g.2.2 _ (Q.v156606 1).w807418 (show s 0 ≤ s 1 by omega)
  obtain ⟨w566682, -, w601328⟩ := g'.2.2 s Q.w807418 le_rfl
  obtain ⟨k, w265582, v, w600593, w733006, w573381⟩ : w117227 E w735378 3 (s 13) (s 3) fun y => v413262 (s 23) (w111714 y) := pE 12
  change v200799 E 3 w278660 w111714 (s 2) at w038366
  change v200799 D M w z (s 2) at w121947
  obtain ⟨A, iA, n746359⟩ := w691979 E _ _ w735378 w392112 w712124.2.1 w712124.2.2.1 w712124.2.2.2.1 (E.w499190 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨w484330.2 w600593, w733006⟩
  replace iA : w926680.w300119 E (s 4) A := ⟨iA.1, iA.2.1, w569026.w708367.w278755 iA.2.2 (Q.p 3 4 (by omega))⟩
  have w012955 := bp.2.2.2.2.1
  have w040448 := w269210.2.2.2.2.1
  have bp' : w748115 D' E (A * p) (s 4) (s 4) := w651009 (w308493 w392112 bp (w582123 iA.1 iA.2.2 w012955)) (by omega) (by omega)
  obtain ⟨q', j₁, w087246, w969268, hj, w271445, w357546, it⟩ := w080424 E D' (A * p) (s 4) w712124.2.1 w392112 w609189 bp'
    (w007634.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace w969268 := w969268.trans (Q.p 4 5 (by omega))
  have w221971 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [w221971] at w357546 it
  generalize D.n / D'.n = e at e0 le w357546 it ⊢
  obtain ⟨-, -, -, w022068, w694726⟩ := w038366.pos
  obtain ⟨-, -, -, w579066, w950693⟩ := w121947.pos
  obtain ⟨-, -, -, w565384, w811684⟩ := w566682.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have w066881 := Q.m 2 3 (a := e) (b := w278660) (by omega) (by omega)
  have w064955 : 0 < M' * (3 * q') := by positivity
  have y' := w007634.2.2.2.1 _ cut.w996675.2.2.2
  have sz : w117227 D' t' (3 * q') (s 11) (s 4) fun y => v413262 (s 23) (j₁ y ^ w278660 • w111714 (w039537 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, w357546 3 k v w600593, ⟨_, y', mul_ne_zero (pow_ne_zero _ (w271445 _ y')) (by
      rwa [w528135, ← w528135 p])⟩, fun y o nz => w017680 (w573381 _ (by
        rw [w528135]
        exact (up w735378 y w274113 o).v481252 iA w012955 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (w271445 y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, w701588, w617143, w074002⟩ := w398963 _ (Q.w392675 Q (fun _ => le_rfl) 6 17).w807418 D' ι' t' (M' * (3 * q')) ⟨w609189, w573091,
    w651009 w007634 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', w064955, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * w278660) w' w277091 r' (fun y => j₁ y ^ w278660 • w111714 (w039537 (A * p) y)) z' M' _ (mul_pos e0 w022068) g'.1
    (show _ ≤ s 6 by omega) (fun i => w414554 (w357546 3 w278660 _ (w038366.w357546 i)) (dvd_mul_left _ _)) w566682 (dvd_mul_right _ _)
    (fun f => it 3 w278660 w277091 w111714 _ _ w' f w038366 w064955) (((sz.v817128 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).v873474 w059037
      ((w601328 11).v817128 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).v817128 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, w306998 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change w134706 (s 24) d₁ at w617143
  simp only [smul_smul] at w074002
  obtain ⟨w342685, w908207, w742504, dA⟩ := w569026.w708367.v532646 iA.1 w012955 iA.2.2
  replace w742504 := w742504.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', w973590⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) w022068
  obtain ⟨c', -⟩ := w130284 D'
  obtain ⟨w879939, -⟩ := w130284 E
  refine ⟨w278660, w022068, by omega, fun N s' Q' w314287 l1 w079641 => ?_⟩
  have w966260 : 0 < q * N * w342685 := by positivity
  obtain ⟨ν, w095620, w516829, co⟩ := w425014 D E r w277091 M 3 w w278660 z w111714 _ _ w966260 w121947 w038366 g.2.1 w662950
  obtain ⟨d₂, w068713, w020316, T1⟩ := hk D E r w277091 M 3 w w278660 z w111714 (s 2) β w463668 lam lE (s 18) _ ν w807418 (by omega) (by omega)
    (w040448.trans (Int.ofNat_le.2 (by omega))) (w012955.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) w966260 w095620 w121947 w038366
    (w082755 w544176 (Q.p 2 5 (by omega)) le_rfl) (w082755 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.v153197 0 1
  have := Q'.v153197 1 2
  have := Q'.v153197 2 3
  have := Q'.v153197 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * w342685 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have w456038 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le w040448)
    have w475049 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le w012955)
    generalize (w825663 D.L ℤ).det.natAbs = a at w516829 w456038
    generalize (w825663 E.L ℤ).det.natAbs = b at w516829 w475049
    have w747348 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have w583709 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have w462446 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have w553964 := w115411 (b := a * b * (M * 3)) (e := D.n ^ 2) w314287 q0 w908207 w095620 (w516829.trans_eq (by simp only [mul_assoc])) w079641
    generalize a * b * (M * 3) = c at w583709 w553964
    generalize D.n ^ 2 = f at w462446 w553964
    have w810668 := Q'.m 1 2 (a := 2 * (q + s' 0 + w342685) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + w342685) + c) * f = u at w810668 w553964
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 w966260) (Nat.one_le_cast.2 w095620))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl w553964) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + w342685 + u) + 2) (by omega))
  have w166225 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace w617143 := W.w249835.mono w617143 w166225
  replace w020316 := W.w249835.mono w020316 lb
  have w635617 : ((w' + e * w278660 : ℕ) : ℝ) * s' 3 + (w278660 + w : ℕ) * s' 3 ≤ s' 5 := by
    have w747348 := Q'.m 3 4 (a := w' + e * w278660) (b := s' 3) (by omega) (by omega)
    have w583709 := Q'.m 3 4 (a := w278660 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add w747348 w583709).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ w068713) (pow_ne_zero _ w701588), W.w249835.mono (W.w249835.mul (W.w249835.pow w020316 _) (W.w249835.pow w617143 _)) w635617,
    fun η w155595 w958949 => ?_⟩
  have i' := w808991 w155595 (w569026.w708367.w886663 iA.1)
  have d' := w312644 (mul_pos q0 w314287) w908207 w958949 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have w561525 := w435160 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ w278660) (show v033979 D'.X _ d₂ w278660 w
    (fun y => j (w039537 (A * p) y) • z (w039537 (η * A⁻¹) (w039537 (A * p) y))) fun y => w111714 (w039537 (A * p) y) from
      ⟨fun i => w315758 (T1.1 i) bp'.2.2.2.1, fun i => w315758 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, w973590, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, w039537 (η * A⁻¹) (w039537 (A * p) y) = w039537 (η * p) y := fun y => by
    rw [← w528135, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.v080436.w823828 iA.1)]
  simp only [smul_smul, e1] at w561525
  rw [show w278660 * (e * w) = w * (e * w278660) by ring]
  exact ⟨_, (v549765 D').mul_mem ((v549765 D').smul_mem ((v549765 D').pow_mem hj w) ρ') (w083994 L.w764984 L.w926741 c' w879939
    (L.w381899 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    w782024 (w064513 (w782024 w561525 lb) (w782024 w074002 w166225) w020316 w617143 w022068 w579066 w565384 (mul_pos e0 w022068)) w635617⟩

theorem v918387 (cut : v468098 D₀ y₀ t₀) (w113447 : w697402 t₀ n w₀ S C₀) (D : w063846) (M : ℕ) : ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), ∀ ι X, v699051 D →
    D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι₀ t w, w691908 t₀ n D ι₀ (X + n) t M ∧ w161820 w₀ S C₀ D t M (X + n) w z := by
  classical
  have ad : ∀ ι X, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X → ∃ ι t, w691908 t₀ n D ι (X + n) t M :=
    fun ι X a b c d e f => let ⟨t, x⟩ := w569026.w708367.w287569 D₀ D ι X X t₀ cut.w996675.1 a c fun i => (cut.inv i).2.2.1
      ⟨ι, t, a, b, w651009 c le_self_add le_self_add, x, d, e, f.trans le_self_add, le_add_self⟩
  by_cases h : ∃ X ι t, w691908 t₀ n D ι X t M
  · obtain ⟨ι₀, t, a⟩ := Nat.find_spec h
    obtain ⟨w, r, z, g⟩ := w113447 D ι₀ _ t M a
    exact ⟨r, z, fun ι X a1 a2 a3 w560602 w531508 w142267 => have l := Nat.find_min' h (ad ι X a1 a2 a3 w560602 w531508 w142267)
      ⟨ι₀, t, w, a.mono l, g.1, g.2.1, fun s q l' => g.2.2 s q (l.trans l')⟩⟩
  · exact ⟨0, 0, fun ι X a1 a2 a3 w560602 w531508 w142267 => (h ⟨_, ad ι X a1 a2 a3 w560602 w531508 w142267⟩).elim⟩

theorem top (w130284 : v783488.w832119) : w424917 := by
  rintro S w059037 em w302158 zp w846178 w425014 la ch hk re fa w691979 w080424 D₀ ⟨y₀, t₀, cr⟩ n
  classical
  have cut : v468098 D₀ y₀ t₀ := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  obtain ⟨w₀, w579066, zp⟩ := w764899 zp cr n
  have w302158 := w398733 (n := n) w059037 w302158 cut
  have em := w993342 em cut w579066 zp
  have w398963 := w832098 w059037 re zp em (w393592 w059037 zp w302158)
  obtain ⟨C₀, w113447⟩ := w951185 w059037 w846178 cut.w996675.2.1 zp w302158 em w398963 (w492887 w059037 la (w393592 w059037 zp w302158))
  obtain ⟨C₁, w329244, w374330⟩ := w374330 w130284 w059037 w425014 hk w691979 w080424 cut w398963 w113447
  obtain ⟨c₁, ch⟩ := ch n
  obtain ⟨c₂, fa⟩ := fa n
  choose r z hz using v918387 cut w113447
  obtain ⟨c, hc⟩ := w960100 (C₁ + c₁ + c₂ + n) n 31
  refine ⟨c, r, z, fun D ι X M w563522 w807418 w269210 M0 w654583 w234606 => ?_⟩
  obtain ⟨s, Q, s0, w641148⟩ : ∃ s, w599178 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', w599178 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨v562041 _ (X + n), w130958, rfl, fun L l =>
    ⟨_, (w130958 (Y := X + n + ⌈L⌉₊)).v156606 24, w130958.v494659 le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (w130958.v153197 0 24))), hc X L l⟩⟩
  have := Q.v153197 0 1
  have := Q.v153197 1 2
  have := Q.v153197 2 3
  have := Q.v153197 3 4
  have := Q.v153197 4 11
  have := Q.v153197 11 17
  have := Q.v153197 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, w166225⟩ := w641148 0 le_rfl
    have := Q'.v153197 0 7
    rw [add_zero] at w166225
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast w166225)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X w563522 w807418 w269210 M0 w654583 w234606
  rw [s0] at a g
  obtain ⟨w121947, ⟨β, lam, w544176⟩, -⟩ := g.2.2 s Q.w807418 le_rfl
  refine ⟨⟨w, w470739 w121947 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' w609189 w007634 w487082 w221829 w872806 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) w807418 (by omega) w121947 β lam (s 17) (Nat.cast_nonneg _)
      (w082755 w544176 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, w079641, w166225⟩ := w641148 _ w702372
    exact ⟨σ, 𝔇, β, h, w961937 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl w079641) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans w166225), h2⟩
  by_cases w396367 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.w249835.mono W.w249835.v122109 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (w396367 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X w609189 (w396367.trans w807418) w007634 w487082 w221829 w872806
  rw [s0] at a' g'
  obtain ⟨-, -, -, w247127, lw⟩ := w121947.pos
  obtain ⟨-, -, -, w570230, lw'⟩ := (g'.2.2 s Q.w807418 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X w807418 w563522 w609189 w007634.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos w396367 (Nat.pos_of_ne_zero fun z => w609189.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have w599009 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => w374330 s Q.w807418 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (w651009 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun w735378 y x ⟨l', w747348, w583709, w462446⟩ =>
      w662836.mono ((f2 p hp).2.2.2.1 t' w735378 _ l' y x w747348 w583709 w462446) w599009) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have w269440 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp w269440
  have w747348 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have w583709 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 w570230, mul_pos p0 (mul_pos e0 w247127), w583709.trans (by omega), fun N w314287 => ?_⟩
  obtain ⟨s', Q', l1, w079641, w166225⟩ := w641148 _ (Real.log_natCast_nonneg N)
  choose! d d0 w833574 hd using fun p hp => hm p hp N s' Q'.w807418 w314287 l1 w079641
  have := Q'.v153197 0 5
  have := Q'.v153197 5 6
  have hT : ∀ T ⊆ 𝓓, w134706 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.w249835.mono (W.w249835.v227210 T d _ fun p m => w833574 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.w249835.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have w285968 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) w166225
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.w249835.mono (W.w249835.pow zp μ) w285968, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, w155595, rfl, w958949⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := w269440 p hp
  refine (hd p hp η w155595 w958949).imp fun j T => ⟨T.1, ?_⟩
  have T1 := w208948 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have w265582 := Nat.le_mul_of_pos_left k (m0 p hp)
  have w074002 := w208948 (w476123 T1 (Nat.pos_of_mul_pos_left p0)) (W.w249835.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le w265582]) w285968)
  rwa [← pow_add, Nat.sub_add_cancel w265582, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at w074002

end w581521.w632733.T
