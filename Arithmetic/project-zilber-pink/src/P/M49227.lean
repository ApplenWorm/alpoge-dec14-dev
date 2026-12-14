import P.M15930
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 w581521.L
open w692049 (v080436 w962158 w277309)
section
variable {p n N N' : ℕ} {Lt : w148367 n} {q : w661628 p} {c c' : ℤ} {h : w295602 n ℚ_[q.1.1]} {τ τ' g : w427199 n (w119390 p)}
theorem w541669.mul (a : w541669 N τ) (b : w541669 N' τ') : w541669 (N * N') (τ * τ') := ⟨Nat.mul_pos a.1 b.1, a.2.1.mul b.2.1,
  w061686.2 fun q => by rw [Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 a.2.2.1 q).w078504 (w061686.1 b.2.2.1 q),
  w061686.2 fun q => by
    rw [Matrix.mul_inv_rev, mul_comm, Nat.cast_mul, ← smul_mul_smul_comm]; exact (w061686.1 b.2.2.2 q).w078504 (w061686.1 a.2.2.2 q)⟩
theorem w260163 (h0 : 0 < N) : w541669 N (1 : w427199 n (w119390 p)) := w429272 h0 (mul_one _) fun _ => ⟨w287349 w701782 _, w287349 w701782 _⟩
theorem w541669.v375454 (a : w541669 N τ) (d : N ∣ N') (h0 : 0 < N') : w541669 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (w260163 (Nat.pos_of_mul_pos_left h0))
theorem w541669.w473680 (a : w541669 N τ) : w291098 N τ := ⟨a.1, 1, one_pos, fun k => w061686.2 fun q => by
  rw [Nat.cast_one, one_smul]; exact (w061686.1 a.2.2.1 q).pow k⟩
theorem w291098.mul (a : w291098 N τ) (b : w291098 N' τ') (k : Commute τ τ') : w291098 (N * N') (τ * τ') := by
  obtain ⟨a0, d, d0, a⟩ := a
  obtain ⟨w277002, d', d1, b⟩ := b
  refine ⟨Nat.mul_pos a0 w277002, d * d', Nat.mul_pos d0 d1, fun m => w061686.2 fun q => ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, ← smul_mul_smul_comm, ((k.smul_left _).smul_right _).mul_pow, ← smul_mul_smul_comm]
  exact (w061686.1 (a m) q).w078504 (w061686.1 (b m) q)
theorem w291098.v375454 (a : w291098 N τ) (d : N ∣ N') (h0 : 0 < N') : w291098 N' τ := by
  obtain ⟨k, rfl⟩ := d
  exact Matrix.mul_one τ ▸ a.mul (w260163 (Nat.pos_of_mul_pos_left h0)).w473680 (.one_right _)
theorem w388226 {θ : w427199 n ℚ} (a : w962158 N θ) : w541669 N (w342685 p θ) := by
  obtain ⟨h0, h1, A, B, a, b⟩ := a
  have e : w342685 p θ * w342685 p θ⁻¹ = 1 := by rw [← w439922, mul_nonsing_inv _ h1.isUnit, w410623]
  exact ⟨h0, .of_mul_eq_one _ e, w061686.2 fun q => by rw [← w556455, ← a]; exact w688415 A,
    w061686.2 fun q => by rw [inv_eq_right_inv e, ← w556455, ← b]; exact w688415 B⟩
variable (Lt q c h τ) in
def w257410 : Prop := (∀ q', q' ≠ q → w122193 q' τ = 1) ∧ ∀ (x : w295602 n ℚ_[q.1.1]) (i : ℤ), ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
  w122193 q τ *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
theorem v556037 (q : w661628 p) : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
theorem w257410.mul (a : w257410 Lt q c h τ) (b : w257410 Lt q c' h τ') : w257410 Lt q (c + c') h (τ * τ') :=
  ⟨fun q' e => by rw [map_mul, a.1 q' e, b.1 q' e, mul_one], fun x i e => by
    rw [map_mul, ← mulVec_mulVec, b.2 x i e, mulVec_smul, a.2 x i e, smul_smul, add_mul, zpow_add₀ (v556037 q), mul_comm]⟩
theorem w257410.pow (a : w257410 Lt q c h τ) (k : ℕ) : w257410 Lt q (k * c) h (τ ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
  | succ k ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul a
theorem w257410.v308409 (a : w257410 Lt q c h τ) (e : τ' * τ = 1) : w257410 Lt q (-c) h τ' :=
  ⟨fun q' b => by rw [← Matrix.mul_one (w122193 q' τ'), ← a.1 q' b, ← map_mul, e, map_one, a.1 q' b], fun x i b => by
    rw [neg_mul, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (v556037 q)), ← mulVec_smul, ← a.2 x i b, mulVec_mulVec, ← map_mul, e,
      map_one, one_mulVec]⟩
theorem w257410.v473848 (a : w257410 Lt q c h τ) (z : w471043 Lt h) (b : Lie.v298013 Lt g) (f : w122193 q g *ᵥ h = h) : Commute τ g := w652441 fun q' => by
  rw [map_mul, map_mul]
  by_cases e : q' = q
  · subst e
    refine w306400 z fun i x k => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, a.2 x i k, mulVec_smul, a.2 _ i (by rw [← mulVec_smul, ← k, w954675.w059037 (w642197 b q').2, f])]
  · rw [a.1 q' e, Matrix.mul_one, Matrix.one_mul]
theorem w974076 {r : ℝ} {m : ℕ} (hm : ‖((q.1.1 ^ m : ℕ) : ℚ_[q.1.1])‖ * r ≤ 1) (a : w413114 r (w122193 q g)) (b : ∀ q', q' ≠ q → w413114 1 (w122193 q' g))
    (q' : w661628 p) : w413114 1 (((q.1.1 ^ m : ℕ) : ℚ_[q'.1.1]) • w122193 q' g) := by
  by_cases e : q' = q
  · subst e
    exact fun i j => (a.smul _ i j).trans hm
  · exact w287349 (b q' e) _
theorem w257410.w063423 (a : w257410 Lt q c h τ) (e : τ * τ' = 1) : ∃ m, w541669 (q.1.1 ^ m) τ := by
  obtain ⟨r, -, b⟩ := w810192 (w122193 q τ)
  obtain ⟨s, -, b'⟩ := w810192 (w122193 q τ')
  obtain ⟨m, hm⟩ := small q.1.1 (max r s)
  exact ⟨m, w429272 (pow_pos q.1.2.pos m) e fun q' =>
    ⟨w974076 hm (fun i j => (b i j).trans (le_max_left _ _)) (fun q' f => a.1 q' f ▸ w978632) q',
      w974076 hm (fun i j => (b' i j).trans (le_max_right _ _)) (fun q' f => (a.v308409 (mul_eq_one_comm.1 e)).1 q' f ▸ w978632) q'⟩⟩
theorem w257410.w473680 (a : w257410 Lt q c h τ) (z : w471043 Lt h) {A : ℕ}
    (b : ∀ (i : ℤ) x, x ≠ 0 → ad Lt _ h *ᵥ x = (i : ℚ_[q.1.1]) • x → 0 ≤ A + c * i) : w291098 (q.1.1 ^ A) τ := by
  obtain ⟨r, -, hr⟩ := z.w236842
  obtain ⟨m, hm⟩ := small q.1.1 r
  refine ⟨pow_pos q.1.2.pos A, _, pow_pos q.1.2.pos m, fun k => w061686.2 (w974076
    (g := (((q.1.1 ^ A : ℕ) : w119390 p) • τ) ^ k) hm (hr _ fun i x x0 e =>
    ⟨((q.1.1 : ℚ_[q.1.1]) ^ (A + c * i)) ^ k, ?_, ?_⟩) fun q' e => w153377.pow (q := q')
      (a := ((q.1.1 ^ A : ℕ) : w119390 p) • τ) (w287349 (a.1 q' e ▸ w978632 : w413114 1 (w122193 q' τ)) _) k)⟩
  · rw [norm_pow, norm_zpow]
    exact pow_le_one₀ (by positivity) (zpow_le_one₀ (norm_pos_iff.2 (v556037 q)) (w968726 q _) (b i x x0 e))
  · rw [smul_pow, ← Nat.cast_pow, show w122193 q (_ • τ ^ k) = (((q.1.1 ^ A) ^ k : ℕ) : ℚ_[q.1.1]) • w122193 q (τ ^ k) from rfl, smul_mulVec,
      (a.pow k).2 x i e, smul_smul, zpow_add₀ (v556037 q), mul_pow, mul_assoc, mul_comm (k : ℤ), _root_.zpow_mul]
    simp
end
theorem w570863 (A w593578 n : ℕ) : ∃ c, ∀ Z i j k : ℕ, 3 ≤ Z → i ≤ (3 * Z) ^ w593578 → j ≤ (3 * Z) ^ w593578 → k ≤ n →
    Le Z (A * (i + j) + k : ℕ) c :=
  ⟨_, fun Z i j k z a b d =>
    have w020316 : (2 : ℝ) ≤ Z := by exact_mod_cast (by omega : 2 ≤ Z)
    have t := ((Le.c w020316 3).v558972 (j := 1) ⟨w020316, Z.cast_nonneg, (pow_one _).ge⟩).w951349 w593578
    ((Le.c w020316 A).v558972 ((t.o153732 a).w173738 (t.o153732 b))).w173738 ((Le.c w020316 n).o153732 d)⟩
variable {D : w063846}
theorem w385834.v569334 {t θ N} (w456816 : w385834 D t θ N) {F : Type} [Field F] [CharZero F] {m : ℕ} (h0 : 0 < m) (v : w295602 D.n F) :
    θ.map Rat.cast ^ m *ᵥ v = v ↔ ad D.L F (v516306 F (w684624 t)) *ᵥ v = 0 := by
  have e : ((θ ^ m - 1).map Rat.cast : w427199 D.n F) = θ.map Rat.cast ^ m - 1 :=
    (map_sub (Rat.castHom F).mapMatrix _ _).trans (by rw [map_pow, map_one]; rfl)
  have k : ∀ x, (θ ^ m - 1) *ᵥ x = 0 ↔ ad D.L ℚ (w684624 t) *ᵥ x = 0 := fun x => by
    rw [sub_mulVec, one_mulVec, sub_eq_zero, (w456816.2.2 m h0).2]
  rw [w549722, ← sub_eq_zero, show θ.map Rat.cast ^ m *ᵥ v - v = (θ ^ m - 1).map Rat.cast *ᵥ v by rw [e, sub_mulVec, one_mulVec]]
  exact ⟨w564671 fun x => (k x).1, w564671 fun x => (k x).2⟩
theorem w385834.y {t θ N y} (w456816 : w385834 D t θ N) (w595534 : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0) : w933418.v159054 θ y = y :=
  (pow_one (θ.map Rat.cast : w427199 D.n ℝ) ▸ (w456816.v569334 one_pos y).2 (by rw [w605519, neg_eq_zero]; exact w595534) :)
theorem w385834.v908891 (w332982 : w851932.w851079) {t θ N y} (w456816 : w385834 D t θ N) (hy : y ∈ D.X) (w595534 : ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0) {F : Type} [Field F]
    [CharZero F] {m : ℕ} (h0 : 0 < m) {A : w427199 D.n F} (c : Commute A (θ.map Rat.cast)) : ∃ i ≤ D.n, ∀ k, 0 < k → ∀ v,
      (A * θ.map Rat.cast ^ (m * i)) ^ k *ᵥ v = v → ad D.L F (v516306 F (w684624 t)) *ᵥ v = 0 ∧ A ^ k *ᵥ v = v := by
  have s : w744042 (θ.map Rat.cast ^ m : w427199 D.n F) := (w744042.map (Rat.castHom F)
    (w332982 D y hy θ w456816.1.2.1.1 (w739145 w456816.1).2.1 (w456816.y w595534)).2.1).v179057 (pow_mem (Algebra.self_mem_adjoin_singleton _ _) m)
  obtain ⟨i, a, b⟩ := w448096 (c.pow_right m) (fun k w450000 v e => by
    rw [sub_mulVec, one_mulVec, (w456816.v569334 h0 v).2 ((w456816.v569334 (Nat.mul_pos h0 w450000) v).1 (by rwa [pow_mul])), sub_self]) fun v e => by
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at e ⊢
    simpa using s.v224196 1 (by simpa using e)
  refine ⟨i, a, fun k w450000 v e => ?_⟩
  rw [pow_mul] at e
  have := b k w450000 v e
  rw [((c.pow_right m).pow_right i).mul_pow, ← mulVec_mulVec, w012059 (w012059 this i)] at e
  exact ⟨(w456816.v569334 h0 v).1 this, e⟩
theorem w385834.v062926 {t θ N} (w456816 : w385834 D t θ N) {F : Type} [Field F] [CharZero F] {g : w427199 D.n F} (a : Lie.v298013 D.L g) {m : ℕ} (h0 : 0 < m)
    (c : Commute g (θ.map Rat.cast ^ m)) : g *ᵥ v516306 F (w684624 t) = v516306 F (w684624 t) := by
  refine w338237 (w084195 D.mem) a (w549722 (F := F) (w684624 t) ▸ Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) ?_ c)
  have := Subalgebra.mem_map.2 ⟨_, (w456816.2.2 m h0).1, (rfl : (Rat.castHom F).mapMatrix.toRatAlgHom _ = _)⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow] at this

theorem w179563 (grp : w993993) (w857745 : w260610) (red : w883958) (rat : w275580) (w546767 : w102268) (w349172 : w387906) (keep : w421698) (w401430 : w700457) (w553964 : w034212) (w826746 : w889314)
    (w332982 : w851932.w851079) : w306342 := fun D C g w996693 => by
  obtain ⟨cG, hG, grp⟩ := grp D C g w996693
  obtain ⟨w151872, hI, w857745⟩ := w857745 D C g w996693
  obtain ⟨w915672, -, red⟩ := red D C g w996693
  obtain ⟨w905775, -, rat⟩ := rat D C g w996693
  obtain ⟨w593578, -, w546767⟩ := w546767 D C g w996693
  obtain ⟨w550517, -, w349172⟩ := w349172 D C g w996693
  obtain ⟨w010438, w236842⟩ := w160935 D.n
  obtain ⟨w548892, w810668⟩ := w570863 (cG * w010438) w593578 (w151872 * D.n)
  refine ⟨cG + w151872 + w915672 + w905775 + w593578 + w550517 + w548892 + 3, by omega, fun p hp e eg hc q P b γ u h2 bs m0 w573261 ⟨U₀, a0, w641148⟩ cg => ?_⟩
  obtain ⟨gp, sub, -, -, tau⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨w596686, w800731⟩ := w857745 p e eg (by omega)
  obtain ⟨r1, r2, -⟩ := red p e eg (by omega)
  have w042049 : 3 < p := by omega
  have w513058 := bs.2.2.2.1
  have u0 : (w825663 D.L ℚ).det ≠ 0 := w084195 D.mem
  have lq : ∀ M, ∀ k ∈ w784683 D p M, w413114 ‖(q.1.1 : ℚ_[q.1.1])‖ (w122193 q k - 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[q.1.1] {w122193 q k} ∧
      ∀ z, ad D.L _ a *ᵥ z = 0 ↔ w122193 q k *ᵥ z = z := fun M k m a => w553964 D _ _ h2 (w642197 (w800731 k m.1).1 q) fun i j => ⟨a i j, by
    rw [inv_eq_right_inv (B := w122193 q k⁻¹) (by rw [← map_mul, K.w282462 w042049 m.1, map_one])]
    exact w061686.1 m.2.2 q i j⟩
  have w433707 : ∀ M, ∀ k ∈ w784683 D p M, w413114 ‖(M : ℚ_[q.1.1])‖ (w122193 q k - 1) := fun M k m => by
    have := w958044.1 (w206640.1 m.2.1 q)
    rwa [map_sub, map_one] at this
  obtain ⟨a, a1, a2⟩ := lq 3 γ w513058 (w670186 w573261 q cg)
  obtain ⟨h, h', z, z', w747348, w583709, w462446⟩ := w641148 a ((w349172 p e eg (by omega) P b γ bs q).v179057 a1)
    fun x m => w684524 (w684314 (keep D C _ _ u U₀ m0 a0) w573261 q) a1 _ (w057460 m)
  have w605533 : ∀ M N, v080436 p M → ∀ θ ∈ w234091 D p, v035323 P (P.v475459 θ) → w541669 N θ → ∀ τ ∈ e.w611110, Commute τ γ → Commute τ θ →
      ∃ i ≤ (M * N * p) ^ w593578, ∃ j ≤ (M * N * p) ^ w593578, i ≠ j ∧ ∃ κ ∈ w784683 D p M, ∃ η ∈ e.w611110, η = τ ^ i * κ * τ⁻¹ ^ j ∧ Commute η γ ∧
        Commute η θ ∧ v035323 P (P.v475459 η) := fun M N l θ m r d τ m' k k' => by
    have t : ∀ (i : ℕ) {x}, Commute τ x → (τ ^ i)⁻¹ * x * τ ^ i = x := fun i x k => by
      rw [Matrix.mul_assoc, ← (k.pow_left i).eq, ← Matrix.mul_assoc, K.w994853 w042049 (w905408 (sub m') i), Matrix.one_mul]
    obtain ⟨i, w674330, j, w630743, ne, κ, w525533, w305028, w449444, w550086, w173977⟩ := w546767 p e eg (by omega) M N γ θ ℕ (Finset.range ((M * N * p) ^ w593578 + 1))
      (fun _ => P) (τ ^ ·) l (by simp) m fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1, r, w905408 (sub m') i,
        by rw [t i k]; exact w760441 w042049 w513058, by rwa [t i k']⟩
    exact ⟨i, Finset.mem_range_succ_iff.1 w674330, j, Finset.mem_range_succ_iff.1 w630743, ne, κ, w525533, _, w305028, by rw [inv_pow'], w449444, w550086,
      ((r2 _ _).2 w173977).1⟩
  have lv : ∀ m, v080436 p (3 * q.1.1 ^ m) := fun m => ⟨Nat.mul_pos three_pos (pow_pos q.1.2.pos m), dvd_mul_right _ _,
    (K.w915672 w042049).mul_left (K.w073250 hp.out q m)⟩
  have w942977 : ∀ x ∈ e.w611110, ∀ k : ℕ, x ^ k ∈ e.w611110 := fun x m k =>
    Nat.rec (pow_zero x ▸ gi.1) (fun k ih => pow_succ x k ▸ (gi.2 _ ih).2.2 _ m) k
  have w136914 : ∀ τ ∈ e.w611110, ∀ j : ℕ, τ⁻¹ ^ j * τ ^ j = 1 := fun τ m j => by rw [inv_pow', K.w994853 w042049 (w905408 (sub m) j)]
  have w385314 : ∀ {i j : ℕ}, i ≠ j → j * (-cG : ℤ) + i * cG ≠ 0 := fun {i j} ne f => ne (by
    have : (cG : ℤ) * i = cG * j := by linarith
    exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 hG.ne') this)
  constructor
  · obtain ⟨τ, w565506, (w381718 : w257410 D.L q cG h τ)⟩ := tau q h z
    obtain ⟨P₀, w, w648140, w188036⟩ := w471043.v469795 z
    obtain ⟨r, w575353, w059037⟩ := w810192 P₀
    obtain ⟨s, s0, bs'⟩ := w810192 P₀⁻¹
    obtain ⟨m, hm⟩ := small q.1.1 (s * r)
    have w962180 : ∀ k ∈ w784683 D p (3 * q.1.1 ^ (m + 1)), w413114 ‖(q.1.1 : ℚ_[q.1.1])‖ (w391106 (w393052 w648140).2 (w393052 w648140).1 (w122193 q k) - 1) := fun k f => by
      rw [w709807]
      refine fun i j => ((bs'.mul (fun i j => (w433707 _ k f i j).trans (w631263 q (dvd_mul_left _ _))) s0.le (norm_nonneg _)).mul w059037
        (by positivity) w575353.le i j).trans ?_
      rw [pow_succ, Nat.cast_mul, norm_mul]
      nlinarith [norm_nonneg (q.1.1 : ℚ_[q.1.1])]
    obtain ⟨i, -, j, -, ne, κ, w525533, η, w305028, w449444, w550086, -, w173977⟩ := w605533 _ 1 (lv (m + 1)) 1 (sub gi.1) (by rw [w560685]; exact (r1 P bs.v014755).1)
      (w260163 one_pos) τ w565506 (w381718.v473848 z (w800731 γ w513058.1).1 ((a2 h).1 (by rw [w605519, w747348, neg_zero]))) (.one_right _)
    have e1 : P₀⁻¹ * w122193 q (τ⁻¹ ^ j) * (w122193 q (τ ^ j) * P₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ P₀, ← map_mul, w136914 τ w565506, map_one, Matrix.one_mul, (w393052 w648140).2]
    have e2 : w391106 e1 (mul_eq_one_comm.1 e1) (w122193 q η) = (diagonal fun a => (q.1.1 : ℚ_[q.1.1]) ^ ((j * (-cG : ℤ) + i * cG) * w a)) *
        w391106 (w393052 w648140).2 (w393052 w648140).1 (w122193 q κ) := by
      simp only [w391106, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← Matrix.one_mul (diagonal _), ← (w393052 w648140).2, Matrix.mul_assoc _ P₀, ← w695267 fun a =>
        (((w381718.v308409 (K.w994853 w042049 (sub w565506))).pow j).mul (w381718.pow i)).2 _ _ (w188036 a), w449444]
      simp only [map_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀, (w393052 w648140).1, Matrix.one_mul, ← Matrix.mul_assoc _ (w122193 q (τ ^ j)), ← map_mul, w136914 τ w565506, map_one,
        Matrix.one_mul]
    refine ⟨η, w305028, w173977, w550086, fun k w450000 => w826746 D _ _ (P₀ * (diagonal fun a => if w a = 0 then 1 else 0) * (P₀⁻¹ * w122193 q (τ⁻¹ ^ j))) h
      (w596686 _ (w942977 η w305028 k) q) (w471043.w833695 z) w583709 ?_ fun v f f' => ?_⟩
    · rw [← Matrix.mul_assoc (ad D.L _ h), ← Matrix.mul_assoc (ad D.L _ h), w695267 w188036, Matrix.mul_assoc P₀, diagonal_mul_diagonal,
        show (diagonal _ : w427199 D.n ℚ_[q.1.1]) = 0 from diagonal_eq_zero.2 (funext fun a => by split_ifs <;> simp [*]),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← one_mulVec v, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hyp (w962180 κ w525533) (w962180 _ (K.w520097 w042049 w525533)) (by
        rw [← map_mul, ← map_mul, K.w994853 w042049 w525533.1, map_one, map_one]) w450000 (j := D.n) (v := (P₀⁻¹ * w122193 q (τ⁻¹ ^ j)) *ᵥ v) (by
          rw [← e2, ← map_pow, ← map_pow, w709807, ← map_pow, show w391106 e1 _ _ = _ * _ * _ from rfl, mulVec_mulVec,
            Matrix.mul_assoc _ (w122193 q (τ ^ j) * P₀), mul_eq_one_comm.1 e1, Matrix.mul_one, ← mulVec_mulVec]
          exact by rw [show (w122193 q (η ^ k) - 1) ^ D.n *ᵥ v = 0 from f, mulVec_zero]) fun a o => ?_, mulVec_zero]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_zero P₀, (mulVec_injective_iff_isUnit.2 w648140).eq_iff] at f'
      have := congrFun f' a
      rwa [mulVec_diagonal, if_pos ((mul_eq_zero.1 o).resolve_left (w385314 ne)), one_mul] at this
  · intro t θ N cN w456816 w595534 w510753
    obtain ⟨h, z, hb, w548106⟩ := w236842 D.L _ h' u0 z'
    have w623347 : ∀ x, ad D.L _ h *ᵥ x = 0 ↔ w122193 q γ *ᵥ x = x := fun x => ((w548106 x).symm.trans (w462446 x).symm).trans (a2 x)
    obtain ⟨τ, w565506, (w381718 : w257410 D.L q cG h τ)⟩ := tau q h z
    have w106333 := w381718.v308409 (K.w994853 w042049 (sub w565506))
    have w915387 := w040802 hp.out w042049 w573261 (w401430 D C _ _ u m0 t w595534)
    have w889947 : w342685 p θ ∈ w234091 D p := K.w803180 w456816.1
    have w315401 : w122193 q (w342685 p θ) *ᵥ h = h := (pow_one (θ.map Rat.cast : w427199 D.n ℚ_[q.1.1]) ▸ (w456816.v569334 one_pos h).2 (by
      rw [w605519, (w623347 _).2 (w852767.1 w915387 q), neg_zero]) :)
    have w592729 : ∀ i : ℕ, v035323 P (P.v475459 (w342685 p θ ^ i)) := fun i => by
      induction i with
      | zero => rw [pow_zero, w560685]; exact (r1 P bs.v014755).1
      | succ i ih => exact (((r2 _ _).2 ih).2.1 ⟨P.y, _, P.E * w933418.v083616 θ⁻¹⟩ (.inr ⟨N, cN, θ, w456816.1, (w456816.y w595534).symm,
          by simp [w300491.v475459, bs.1, pow_succ'], by rw [Matrix.mul_assoc, ← w728465, K.w840396 w456816.1, w501138, Matrix.mul_one]; rfl⟩)).v761929 P.E
    have w838523 := w381718.v473848 z (w800731 γ w513058.1).1 ((w623347 h).1 (w567354 h))
    have w799982 := w381718.v473848 z (w800731 _ w889947).1 w315401
    have w950310 : w541669 N (w342685 p θ) := w388226 (w739145 w456816.1)
    obtain ⟨i, w674330, j, w630743, ne, κ, w525533, η, w305028, w449444, w550086, w173977, w426855⟩ := w605533 _ N (lv 1) _ w889947 (pow_one (w342685 p θ) ▸ w592729 1) w950310 τ w565506 w838523 w799982
    have w298574 : Commute κ γ := by
      have := (((w665366 (gi.2 _ w565506).1 w838523).pow_left i).mul_left w550086).mul_left (w838523.pow_left j)
      rwa [w449444, Matrix.mul_assoc, Matrix.mul_assoc, w136914 τ w565506, Matrix.mul_one, ← Matrix.mul_assoc, w136914 τ w565506, Matrix.one_mul] at this
    have w579632 := (w800731 κ w525533.1).1
    have w336309 : w122193 q κ *ᵥ h = h := by
      obtain ⟨x, -, w838305⟩ := lq _ κ w525533 fun i j => (w433707 _ κ w525533 i j).trans (w631263 q ((dvd_pow_self _ one_ne_zero).mul_left _))
      have := (w838305 a).2 (w338237 u0 (w642197 w579632 q) (Algebra.commute_of_mem_adjoin_singleton_of_commute a1 (w298574.map (w122193 q))))
      exact (w838305 h).1 (by rw [w605519, (w548106 x).1 ((w462446 x).1 (by rw [w605519, this, neg_zero])), neg_zero])
    have T := (w106333.pow j).mul (w381718.pow i)
    have w871836 : η = τ⁻¹ ^ j * τ ^ i * κ := by
      rw [w449444, ← ((w106333.pow j).v473848 z ⟨((gi.2 _ (w942977 τ w565506 i)).1).mul w579632.1, w954675.mul (w800731 _ (w905408 (sub w565506) i)).1.2 w579632.2⟩ (by
        rw [map_mul, ← mulVec_mulVec, w336309, (w381718.pow i).2 h 0 (by simp [w567354])]; simp)).eq, Matrix.mul_assoc]
    have w691950 := T.v473848 z w579632 w336309
    have w017321 : κ ∈ w784683 D p 3 := ⟨w525533.1, fun i j q' => (w525533.2.1 i j q').trans (w631263 q' (dvd_mul_right _ _)), w525533.2.2⟩
    obtain ⟨_, hy, -⟩ := bs.v014755.1
    obtain ⟨k, w456038, w475049⟩ := w456816.v908891 w332982 hy w595534 hI (w173977.map (w122193 q))
    have w416754 : w342685 p θ ^ (w151872 * k) ∈ e.w611110 := pow_mul (w342685 p θ) w151872 k ▸ w942977 _ (w800731 _ w889947).2 k
    have w930832 := (gi.2 _ w305028).2.2 _ w416754
    have w314287 : 0 < q.1.1 * N := Nat.mul_pos q.1.2.pos w456816.1.1
    have w269440 : ∀ a b c, a + b ≤ c → q.1.1 ^ a * 1 * N ^ b ∣ (q.1.1 * N) ^ c := fun a b c f => by
      rw [mul_one, mul_pow]
      exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
    have fx : ∀ m, 0 < m → ∀ v, w122193 q η ^ m *ᵥ v = v → w122193 q γ *ᵥ v = v := fun m m1 v f => by
      have w916867 := w642197 (w800731 _ (w905408 (sub w305028) m)).1 q
      have w889278 : w122193 q (η ^ m) *ᵥ h = h := map_pow (w122193 q) η m ▸ w012059 (by
        rw [w871836, map_mul, ← mulVec_mulVec, w336309, T.2 h 0 (by simp [w567354])]; simp) m
      refine (w623347 v).1 (z.v569334 (W := LinearMap.eqLocus (w122193 q (η ^ m)).mulVecLin .id) (fun v (f : w122193 q (η ^ m) *ᵥ v = v) =>
        (w954675.w059037 w916867.2 h v).trans (by rw [w889278, f]; rfl)) (fun l w702372 v (f : w122193 q (η ^ m) *ᵥ v = v) o => by_contra fun v0 => ?_) v (map_pow (w122193 q) η m ▸ f :))
      replace f := congrArg norm f
      rw [w871836, w691950.eq, w691950.symm.mul_pow, map_mul, ← mulVec_mulVec, w413114.v939934 (w958044.1 ((w367226 w017321 q).1.pow m))
        (w958044.1 ((w367226 w017321 q).2.pow m)) (by rw [← map_mul, w136914 κ (w892388 w017321), map_one]), (T.pow m).2 v l o, norm_smul,
        mul_eq_right₀ (norm_ne_zero_iff.2 v0), norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) Padic.norm_p_lt_one.ne] at f
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m1.ne') (w385314 ne)) w702372 f
    refine ⟨_, w930832, ((r2 _ _).2 (w592729 _)).2.1 _ (.inl (w734951 (P := P) _ _ ▸ ((r2 _ _).2 w426855).2.2 _ (sub w416754))),
      w550086.mul_left (Commute.pow_left (w876351 w456816.2.1 (w800731 γ w513058.1).1 w915387).symm _), fun m m1 v v' f f' => ?_,
      w852767.2 fun q' => w456816.v062926 (w642197 (w800731 _ (sub w930832)).1 q') one_pos (pow_one (θ.map Rat.cast : w427199 D.n ℚ_[q'.1.1]) |>.symm ▸
        (w173977.mul_left ((Commute.refl _).pow_left _)).map (w122193 q')), ?_, ?_⟩
    · have t : ∀ v, w122193 q ((η * w342685 p θ ^ (w151872 * k)) ^ m) *ᵥ v = v → _ := fun v f => w475049 m m1 v (by
        rwa [map_pow, map_mul, map_pow] at f)
      exact w581732 q w573261 w510753 (t v f).1 (t v' f').1 (fx m m1 v (t v f).2) (fx m m1 v' (t v' f').2)
    · refine ((w871836 ▸ (T.w473680 z (A := cG * w010438 * (i + j)) fun l x x0 o => ?_).mul (w760441 w042049 w017321).w473680 w691950).mul (w950310.pow _).w473680
        (w173977.pow_right _)).v375454 (w269440 _ _ _ ?_) (pow_pos w314287 _)
      · have := abs_le.1 (hb l x x0 o)
        have a1 := mul_nonneg (mul_nonneg cG.cast_nonneg i.cast_nonneg) (neg_le_iff_add_nonneg'.1 this.1)
        have a2 := mul_nonneg (mul_nonneg cG.cast_nonneg j.cast_nonneg) (sub_nonneg.2 this.2)
        push_cast
        linarith
      · rw [pow_one, mul_assoc 3, mul_assoc 3] at w674330 w630743
        exact_mod_cast (w810668 _ i j _ (h2.trans_le ((Nat.le_mul_of_pos_right _ w456816.1.1).trans (Nat.le_mul_of_pos_right _ hp.out.pos)))
          w674330 w630743 (Nat.mul_le_mul_left _ w456038)).up (j := cG + w151872 + w915672 + w905775 + w593578 + w550517 + w548892 + 3) (by omega)
    · obtain ⟨m, d⟩ := T.w063423 (K.w282462 w042049 (K.w893178 (w905408 (K.w690378 w042049 (sub w565506)).2 j) (w905408 (sub w565506) i)))
      exact ⟨_, ((w871836 ▸ d.mul (w760441 w042049 w017321)).mul (w950310.pow _)).v375454 (w269440 _ _ _ le_rfl) (pow_pos w314287 _)⟩

end w581521.w380013
