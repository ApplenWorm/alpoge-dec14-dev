import P.M52699
import P.M86769
import P.M93955
import P.M07053

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G.I
open Matrix w581521.L w581521.w926680 w581521.w926680.U Filter Topology
open W (w997872 w225675 v699051)
open NormedSpace (exp)
open N.w931005 (w374330 v401834 w790841)
open scoped N.w931005
open Complex hiding exp
open P (w350410)
open H (v990159 w820551 w206181)
variable {D : w063846} {γ : w473129 D.n}
theorem w233726 (w857745 : w569026.w260610) (s : v699051 D) {M : ℕ} (d : 3 ∣ M) (h : γ ∈ D.w499190 M) : γ.1.map (Int.castRingHom ℝ) ∈ w997872 D := by
  choose A hA using fun i j => (Int.natCast_dvd_natCast.2 d).trans ((((w229411 D M).1 γ).1 h).2 i j)
  convert w857745 D (w277309 γ) 1 s ((w229411 D M).2 γ (w206181 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [w277309, Matrix.one_apply, this]) using 1
  exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem w780666 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (h : T ≤ l * ‖j‖ ^ 2) (m : ℕ) : ‖1 / j ^ (2 * m)‖ * (l * ‖j‖ ^ 2) ^ m = l ^ m := by
  have : ‖j‖ ≠ 0 := fun z => by rw [z] at h; linarith
  rw [norm_div, norm_one, norm_pow, pow_mul, mul_pow]
  field_simp
theorem v159054 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (q : T ≤ l * ‖j‖ ^ 2) {e ν m : ℕ} (k : e * (ν + 1) ≤ m) :
    ‖1 / j ^ (2 * m)‖ * ((l * ‖j‖ ^ 2) ^ e) ^ ν * (l * ‖j‖ ^ 2) ^ e ≤ l ^ m := by
  rw [← w780666 t q m, mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) k) (norm_nonneg _)
theorem v202846 {ι p : Type} {f : ι → p → ℤ} {j : ι → ℂ} {i₁ : ι} {T Λ : ℝ} {e ν m a ζ M : ℕ} (w846178 : ∀ (β : ι → ℝ) (F : ι → ℂ) (K : ℝ), 0 ≤ K →
    (∀ i, 1 ≤ β i ∧ (∀ q, |(f i q : ℝ)| ≤ β i) ∧ ‖F i‖ * β i ^ ν ≤ K) → ‖∑' i, F i‖ ≤ K * 2 ^ ζ) (t : 2 ≤ T)
    (s : Summable fun i => 1 / j i ^ (2 * m)) (h : ∀ i, T ≤ Λ * ‖j i‖ ^ 2 ∧ ∀ q, |(f i q : ℝ)| ≤ (Λ * ‖j i‖ ^ 2) ^ e ∧
      (M : ℤ) ∣ f i q - f i₁ q) (w379032 : Function.Injective f) (w475049 : Λ * ‖j i₁‖ ^ 2 = T ^ a) (k : e * (ν + 1) ≤ m)
    (w610521 : T ^ (a * m + ζ + 1 + 1) ≤ M) : ‖1 / j i₁ ^ (2 * m)‖ ≤ 2 * ‖∑' i, 1 / j i ^ (2 * m)‖ := by
  have w303567 := w780666 t (h i₁).1 m
  have w824431 := fun q => ((h i₁).2 q).1
  rw [w475049, ← pow_mul] at w303567 w824431
  have w353047 := w052607 t (le_refl (T ^ (a * m))) (pow_le_pow_left₀ zero_le_two t ζ) (by positivity)
  replace w353047 := (w533347 t (w533347 t w353047 w353047) (w533347 t w353047 w353047)).trans w610521
  have w629055 := (w487574 t (Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_right e ν.succ_pos).trans k))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := ζ) one_le_two))
  classical
  have w839076 := w846178 _ (fun i => if i = i₁ then 0 else 1 / j i ^ (2 * m)) (‖1 / j i₁ ^ (2 * m)‖ / 2 / 2 ^ ζ) (by positivity) fun i =>
    ⟨one_le_pow₀ (by linarith [(h i).1]), fun q => ((h i).2 q).1, by
      split_ifs with q
      · rw [norm_zero, zero_mul]
        positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (w379032.ne q)
      have w087246 := Int.cast_mono (R := ℝ) (Int.le_abs_of_dvd (sub_ne_zero.2 hp) ((h i).2 p).2)
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at w087246
      replace w087246 := w087246.trans ((abs_sub _ _).trans (add_le_add ((h i).2 p).1 ((w824431 p).trans w629055)))
      rw [div_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans ((h i).2 p).1) _)))).trans ((v159054 t (h i).1 k).trans w303567.ge)) (by positivity)
      linarith [show 0 ≤ T ^ (a * m) * 2 ^ ζ by positivity]⟩
  have w670006 := norm_le_add_norm_add (1 / j i₁ ^ (2 * m)) (∑' i, if i = i₁ then 0 else 1 / j i ^ (2 * m))
  rw [← s.tsum_eq_add_tsum_ite i₁] at w670006
  rw [div_mul_cancel₀ _ (by positivity)] at w839076
  linarith
theorem w361913 {p q : Type} [Fintype p] [Fintype q] (Z : w473129 D.n → Matrix p q ℤ) {ν e r : ℕ} (l : Fintype.card (p × q) ≤ ν) {g : w427199 D.n ℂ}
    (w022695 : ∀ γ γ', Z γ = Z γ' → D.w825404 (g * v930430 D γ) = D.w825404 (g * v930430 D γ')) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ u ∈ D.X, ∃ Λ ≤ A * (1 + ‖u‖) ^ r,
      ∀ γ, w323984 D.L D.y₀ γ → 1 ≤ Λ * ‖D.w825404 (g * v930430 D γ) u‖ ^ 2 ∧ w732326 ((Z γ).map (Int.castRingHom ℝ)) ((Λ * ‖D.w825404 (g * v930430 D γ) u‖ ^ 2) ^ e)) :
    B.w830823 g (3 ^ ν * A ^ (e * ν + 1)) ((r + 2) * (e * ν + 1)) := fun u mu => by
  obtain ⟨Λ, w456038, h⟩ := h u mu
  have s1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖u‖ = s at w456038 s1 ⊢
  have w450000 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (n := r) s1)
  have w475049 : ∀ v : ℝ, 1 ≤ v → 3 ^ ν * (A * s ^ r * v ^ 2) ^ (e * ν + 1) ≤ 3 ^ ν * A ^ (e * ν + 1) * (s * v) ^ ((r + 2) * (e * ν + 1)) :=
    fun v v1 => by
      rw [pow_mul _ (r + 2), mul_assoc (3 ^ ν), ← mul_pow, mul_pow s, mul_assoc]
      gcongr <;> omega
  refine ⟨fun γ ia => ?_, fun v v1 S hs => ?_⟩
  · have w824431 := w475049 1 le_rfl
    rw [one_pow, mul_one, mul_one] at w824431
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 ((h γ ia).1.trans ?_)) (mul_le_mul_of_nonneg_right (((le_self_pow₀ w450000
      (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans w824431) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (w456038.trans (le_self_pow₀ w450000 two_ne_zero)) (sq_nonneg _)
  have w303567 := one_le_mul_of_one_le_of_one_le w450000 (one_le_pow₀ (n := 2) v1)
  choose! γ hγ using hs
  refine (v728609 S (fun φ => Z (γ φ)) (fun φ a φ' a' q => (hγ φ a).2.1.trans ((congrArg (fun (F : w295602 D.n ℝ → ℂ) (x : D.X) => F x.1)
    (w022695 _ _ q)).trans (hγ φ' a').2.1.symm)) (one_le_pow₀ (n := e) w303567) fun φ a i j => ((h _ (hγ φ a).1).2 i j).trans (pow_le_pow_left₀
      (zero_le_one.trans (h _ (hγ φ a).1).1) (mul_le_mul w456038 (pow_le_pow_left₀ (norm_nonneg _) (hγ φ a).2.2 2) (sq_nonneg _)
        (zero_le_one.trans w450000)) _)).trans (le_trans ?_ (w475049 v v1))
  rw [mul_comm (Fintype.card q), ← Fintype.card_prod, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l) (pow_le_pow_right₀ w303567 ((Nat.mul_le_mul_left _ l).trans (Nat.le_succ _)))
    (by positivity) (by positivity)
theorem w617739 {b : D.w498032} {x y k Y : w295602 D.n ℝ} {g : w427199 D.n ℂ} (w747348 : w653137 b x k) (w679729 : ad D.L ℝ k *ᵥ Y = Y) (t1 : D.w062698 (I • v337716 Y) x y)
    (t2 : ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.w062698 (I • v337716 (σ • Y)) x y) (g1 : ∀ z, D.v132842 D.y₀ * g * D.e2 (b.w366591 z) = D.v132842 D.y₀ * g)
    (g2 : ‖D.w825404 g x‖ ^ 2 = v376252 D x) : ‖D.w825404 g y‖ ^ 2 ≤ v376252 D y * w926680.w687699 D y x := by
  obtain ⟨c, rfl⟩ : ∃ c, H.w249891 b c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((w747348.top Y).1 w679729)
  replace t1 : N.w165337 D (H.G b c I) x y := by rw [H.G, H.w345340]; exact t1
  have hx := w747348.mem.1
  have w456038 := pow_le_pow_left₀ (norm_nonneg _) (H.w287314 hx (fun ζ z => H.w005637 hx (by
    rw [H.G, H.w345340, show (I * ζ.im) • v337716 (H.w249891 b c) = I • v337716 (ζ.im • H.w249891 b c) from funext fun i => by simp [v337716, mul_assoc]]
    exact t2 _ z)) zero_le_one (show 1 ≤ 2 * I.im by simp)) 2
  have w475049 := H.w982918 hx t1 g
  rw [show D.w825404 (g * _) x = D.w825404 g x by rw [w063846.w825404, ← mul_assoc, H.G, g1, w063846.w825404]] at w475049
  rw [w475049, norm_mul, mul_pow] at g2
  rw [ofReal_one, mul_one] at w456038
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (norm_pos_iff.2 (H.w452934 hx t1)) 2) (pow_pos (norm_pos_iff.2 (H.w061174 hx t1)) 2))
  rw [← mul_assoc, g2, mul_mul_mul_comm, H.w915672 hx t1, H.w256488 hx t1, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left w456038 (w820551 hx).le

theorem w356599 (w857745 : w569026.w260610) (nu : w181703) (w652651 : w047011) (w036286 : w767859) (w942729 : w240711) (n : ℕ) : ∃ c k : ℕ, 0 < k ∧ ∀ D : w063846, D.n ≤ n → v699051 D →
    ∃ Φ : ℕ → w295602 D.n ℝ → ℝ, ∀ T M y x h, w421579 D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.w387038 M k E ∧
      1 ≤ 2 * (w225675 D k E y * √(w926680.w687699 D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, w036286⟩ := w036286 n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨c₂, w169351⟩ := w862357 w652651 n ν c₁
  obtain ⟨a, e, co⟩ := v537254 nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, w846178⟩ := w413046
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have w066881 : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, w582664⟩ := w668707 D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / v376252 D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S w654583 w610521 => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := w659545 S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, w357546, w679729, t1, t2⟩ := H.w038768 hx S.pt.2.2.1
  obtain ⟨b, w747348, w583709⟩ := (w036286 D l T 1 y x h s τ κ one_pos S w357546).2.2.1
  obtain ⟨p1, p2⟩ := v477196 one_pos S w357546
  obtain ⟨g, N, w966260, g1, g2, w983981⟩ := v233583 w764984 w926741 H.w109143 v990159 D b x _ w747348
  have N2 := w966260.trans l
  have w079641 : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, w247127, w187560, w850106, w392929, w705478⟩ := w169351 D T N _ x P b.N l N2 w079641 K w583709
  obtain ⟨d0, wK, w630743, w983981⟩ := w983981 d W w850106 w392929 w705478
  have w166225 : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul w247127 w079641
  have pt : ∀ u ∈ D.X, ∀ (F : w427199 D.n ℝ) (Q : w473129 D.n) L ℓ γ, w323984 D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      w732326 L ℓ → 0 ≤ ℓ → (W * w687699 (Fin N) γ.1).map (Int.castRingHom ℝ) * (w687699 (Fin N) F * L) =
        (W * w687699 (Fin N) γ.1).map (Int.castRingHom ℝ) * w687699 (Fin N) (w656176 ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / v376252 D u * ‖D.w825404 (g * v930430 D γ) u‖ ^ 2 ∧ w732326 ((W * w687699 (Fin N) γ.1 * w687699 (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / v376252 D u * ‖D.w825404 (g * v930430 D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL w702372 eL => by
    obtain ⟨σ, p, k, R, w118748, w460362, rk, w568829, hR, e1, e2, w694113⟩ := w983981 u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (w433610 _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 w079641 w247127 d0 K w187560 _ F p k L R ℓ σ _ _ u mu hF hL w702372 (w820551 mu) w118748 w460362 rk w568829 hR (w376731 (w376731 w392929 γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) w694113
  have w022695 : ∀ γ γ' Q : w473129 D.n, W * w687699 (Fin N) γ.1 * w687699 (Fin N) Q.1 = W * w687699 (Fin N) γ'.1 * w687699 (Fin N) Q.1 →
      D.w825404 (g * v930430 D γ) = D.w825404 (g * v930430 D γ') := fun γ γ' Q e => funext fun u => (w630743 _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * w687699 (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, w433610, Matrix.mul_assoc, w569985, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have w902116 := fun u (mu : u ∈ D.X) γ ia => (w450089 (T := 0) (w396750 (w915505 mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (w867806 q.1 q.2.1) (w093279 (w582664 u mu).1.2.1 N2 (w674483 (w582664 u mu).1 q.2.1)) (by positivity)
      (by rw [← w557286, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, w674276, w780643, w459993, w545248⟩ := w488423 v990159 w942729 M (k := 2 * m) (w361913 _ w166225 (fun _ _ => w022695 _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have w450000 := (nu D l u mu _ w350410).2.2.1
      rw [w926680.w687699, A.w594646 v990159 mu, w922673 v990159, norm_one, one_pow, div_one, mul_one] at w450000
      refine (div_le_iff₀ (w820551 mu)).2 ((le_mul_of_one_le_right (by positivity) (w450000.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((w564210 _ _).ge.trans' ((w130284 w350410).w374192 _))) (w582664 u mu).2 _) (w820551 mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (w902116 u mu γ ia).imp_left T1.trans⟩) (by omega)
  have w379032 : ∀ Q : w473129 D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * w687699 (Fin N) (γ i).1 * w687699 (Fin N) Q.1) p.1 p.2 := fun Q i j q => w780643 i j (w022695 _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, w459993, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => w902116 u mu _ (w206181 (w674276 i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact w846178 _ _ _ _ _ _ _ w166225 (w379032 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (w820551 mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (v159054 t (q i).1 w066881)⟩
  clear w902116 w582664 nu co w169351 w036286 w983981 w187560 w850106 w392929 w705478 w459993
  have w445233 := S.pt.2.2.2
  rw [← w445233] at t1
  have hy := t1.1
  have gy := w820551 hy
  obtain ⟨χ, hχ⟩ := w592885 (p := Fin d) (κ := Fin N) p1
  have re : w379299 D (exp (ad D.L ℝ h)) := w445618 D h
  have w456038 : ‖D.w825404 g y‖ ^ 2 = Real.exp χ ^ 2 * v376252 D y := by
    have w456038 := congrArg norm (w630743 ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← w433610, w567117, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * w687699 _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => w745881 (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have w475049 := A.w900572 re hx
    rw [show D.w825404 (g * Matrix.map _ ofRealHom) x = _ from A.w129199 re hx g, ← w445233, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at w456038
    rw [← w445233] at w475049
    refine mul_right_cancel₀ (w820551 hx).ne' ?_
    generalize ‖w917840 D _ x‖ = J, ‖D.w825404 g y‖ = j, ‖D.w825404 g x‖ = i at w456038 w475049 g2
    linear_combination (v376252 D y * (j * J + Real.exp χ * i)) * w456038 - j ^ 2 * w475049 + Real.exp χ ^ 2 * v376252 D y * g2
  obtain ⟨F, F', δ, f1, f2, w207706⟩ := w450089 (w396750 (w915505 hx)) (w319779 (w915505 hx) ((w925571 (w915505 hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    w687699 (Fin N) (F' * w656176 ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (w206181 (w674276 i)) (fun j => by
      rw [← mulVec_mulVec, w445233, w187285 re.1, w867806 f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (w093279 t N2 (w674483 K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show w687699 (Fin N) (w656176 ℝ P) = w687699 (Fin N) F * w687699 (Fin N) (F' * w656176 ℝ P) by rw [← w557286, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [w207706, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        w557286 F, show w687699 (Fin N) (diagonal _) = _ from w160188 _, Matrix.map_mul, w433610]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 w207706 hχ (fun w m μ l z a => w076517 (p2 μ l z a) m) wK (w233726 w857745 sp w654583 (w674276 i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have w475049 : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / v376252 D y * ‖D.w825404 (g * v930430 D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(w545248 y hy).1, w456038, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * w687699 (Fin N) (γ i).1 * w687699 (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * w687699 (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, w433610, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((w229411 D M).1 _).1 (w674276 i)).2 a b)).symm, ← w433610,
      w567117, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have w839076 := v202846 (w846178 _ _ _ _ · · · w166225 (w379032 P)) t (w545248 y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (w379032 P) w475049 w066881
      (by exact_mod_cast w610521)
  have w575353 : 0 ≤ w926680.w687699 D y x := div_nonneg (mul_pos gy (w820551 hx)).le (sq_nonneg _)
  have w085402 : 0 < ‖D.w825404 g y‖ ^ 2 := w456038 ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [w225675, mul_comm 2 m, pow_mul (v376252 D y), pow_mul (w926680.w687699 D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg w575353 _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul w839076 (pow_le_pow_left₀ w085402.le (w617739 w747348 w679729 t1 t2 g1 g2) m)
    (pow_nonneg w085402.le _) ((norm_nonneg _).trans w839076))
  rw [(w545248 y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos w085402 m).ne']

end w581521.w964983.G.I
