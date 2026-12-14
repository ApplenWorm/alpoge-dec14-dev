import P.M51723
import P.M83121
import P.M95548
import P.M68619

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w710869
open Matrix Polynomial
open L (w954675)
open w692049 (v080436 w277309 w962158)
open w851932 (w022064 w937951)
variable {p n : ℕ} {δ : w427199 n ℚ}
theorem w479204 {a : ℚ} (h : IsIntegral ℤ (a : ℂ)) : ∃ k : ℤ, (k : ℚ) = a :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem v817048 (a : ℂ) (h : ∀ σ : ℂ ≃+* ℂ, σ a = a) (i : IsIntegral ℤ a) : ∃ k : ℤ, a = k := by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 (w851932.w046201 ⊥ fun σ _ => h σ)
  obtain ⟨k, rfl⟩ := w479204 i
  exact ⟨k, map_intCast _ _⟩
theorem w504572 (P : ℚ[X]) : aeval (w933418.v083616 δ) (P.map (algebraMap ℚ ℂ)) = w933418.v083616 (aeval δ P) :=
  (aeval_map_algebraMap _ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)
abbrev w816339 (δ : w427199 n ℚ) := (w937951 δ).toFinset
theorem w566685 {b : ℂ} : b ∈ w816339 δ ↔ b ∈ w022064 δ := Set.Finite.mem_toFinset _
theorem w597172 {x : w816339 δ → ℂ} (h : w581521.w710869.Eqv x) : ∃ P : ℚ[X], ∀ b : w816339 δ, aeval b.1 P = x b := by
  classical
  obtain ⟨P, k⟩ := w851932.w034678 (minpoly ℚ δ) (fun a => if m : a ∈ w816339 δ then x ⟨a, m⟩ else 0) fun σ a m => by
    rw [dif_pos (w566685.2 m), dif_pos (w566685.2 (w851932.v482624 σ m))]; exact h σ _ _ rfl
  exact ⟨P, fun b => (k b (w566685.1 b.2)).trans (dif_pos b.2)⟩
theorem w221963 (h : w851932.w153377 3 δ 1) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (l : w816339 δ → V), Function.Injective l ∧
    ∀ a b d : w816339 δ, d.1 = a * b → l d = l a + l b := by
  obtain ⟨v, o⟩ := w851932.w578716 Nat.prime_three
  have k := fun b : w816339 δ => w851932.w057085.w305471 v o h (w566685.1 b.2)
  haveI : IsMulTorsionFree (w851932.w057085.Γ v) := ⟨fun m m0 x y e => div_eq_one.1 (Subtype.ext (w851932.w057085.w589363 v m0 _ (x / y).2
    (congrArg Subtype.val ((div_pow x y m).trans (div_eq_one.2 e)))))⟩
  let u : w816339 δ → Additive (w851932.w057085.Γ v) := fun b => .ofMul ⟨.mk0 b fun e => by simpa [e] using w851932.w057085.w654060 v (k b), k b⟩
  exact ⟨_, _, inferInstance, fun b => DivisibleHull.coeAddMonoidHom _ (u b), fun a b e => Subtype.ext
    (congrArg (fun x => x.toMul.1.1) (DivisibleHull.coe_injective e)), fun a b d e =>
      (congrArg _ (show u d = u a + u b from congrArg Additive.ofMul (Subtype.ext (Units.ext e)))).trans (map_add _ _ _)⟩
def w806074 (δ : w427199 n ℚ) : Submonoid (w427199 n ℚ) := (⨅ b : w816339 δ, (integralClosure ℤ ℂ).toSubmonoid.comap (aeval (R := ℚ) b.1)).map (aeval δ)
theorem w438876 {P : ℚ[X]} {F : ℕ} (h : ∀ b : w816339 δ, IsIntegral ℤ (F * aeval b.1 P)) : (F : ℚ) • aeval δ P ∈ w806074 δ :=
  ⟨(F : ℚ) • P, Submonoid.mem_iInf.2 fun b => by
    rw [Submonoid.mem_comap, map_smul, Rat.smul_def, Rat.cast_natCast]; exact h b, map_smul _ _ _⟩
variable (s : (minpoly ℚ δ).Separable)
include s
theorem w934739 (P : ℂ[X]) (h : ∀ b ∈ w816339 δ, P.eval b = 0) : aeval (w933418.v083616 δ) P = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero (w851932.w057085.w377413 s fun b m => h b (w566685.2 m)) (by
    rw [w504572, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero)
theorem v791575 {x : w816339 δ → ℂ} (h : w581521.w710869.Eqv x) (z : ∀ b, x b ≠ 0) {P : ℚ[X]} (k : ∀ b : w816339 δ, aeval b.1 P = x b) :
    ∃ (u : (w427199 n ℚ)ˣ) (P' : ℚ[X]), u.1 = aeval δ P ∧ u⁻¹.1 = aeval δ P' ∧ ∀ b : w816339 δ, aeval b.1 P' = (x b)⁻¹ := by
  obtain ⟨P', k'⟩ := w597172 (x := fun b => (x b)⁻¹) fun σ a b e => by rw [map_inv₀, h σ a b e]
  have : aeval δ P * aeval δ P' = 1 := by
    rw [← map_mul, ← map_one (aeval (R := ℚ) δ), ← sub_eq_zero, ← map_sub]
    refine Matrix.map_injective Rat.cast_injective (((w504572 _).symm.trans (w934739 s _ fun b m => ?_)).trans (Matrix.map_zero _ Rat.cast_zero).symm)
    rw [eval_map_algebraMap, map_sub, map_mul, k ⟨b, m⟩, k' ⟨b, m⟩, map_one, mul_inv_cancel₀ (z _), sub_self]
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, P', rfl, rfl, k'⟩
omit s
theorem small (n : ℕ) : ∃ c : ℕ, ∀ (p m B Q : ℕ) (δ : w427199 n ℚ), (minpoly ℚ δ).Separable → w851932.w153377 3 δ 1 → 0 < m → 0 < B → 2 ≤ Q →
    (∀ b ∈ w816339 δ, ‖b‖ = 1 ∧ IsIntegral ℤ (m * b)) → (∀ (s : Finset ℕ) (x : ℕ → (w427199 n ℚ)ˣ) (F : ℕ → ℕ),
      (∀ i ∈ s, (∃ P, w851932.w068089 (w022064 δ) P ∧ (x i).1 = aeval δ P) ∧ (F i : ℚ) • (x i).1 ∈ w806074 δ ∧ (F i : ℚ) • (x i)⁻¹.1 ∈ w806074 δ) → B < s.card →
      ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∀ q : w661628 p, ¬ q.1.1 ∣ F i * F j → w153377 q 1 (w705934 p ((x i)⁻¹ * x j)).1) →
    ∃ F Δ : ℕ, 0 < F ∧ F.Coprime Q ∧ F ≤ (Q * B * m) ^ c ∧ 0 < Δ ∧ Δ ≤ (Q * B * m) ^ c ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F → ∀ o ∈ w806074 δ, w153377 q 1 ((Δ : w119390 p) • w342685 p o) := by
  obtain ⟨c, w002935⟩ := w581521.w710869.w002935 v817048 n
  refine ⟨((2 * c + 3) * c * 2 + 1) * (n * n + 1), fun p m B Q δ s w915672 m0 w858269 w565278 h cn => ?_⟩
  obtain ⟨V, _, _, l, l1, w079641⟩ := w221963 w915672
  have w229224 : (w816339 δ).card ≤ n := (Set.ncard_eq_toFinset_card _ _).symm.trans_le ((ncard_rootSet_le _ _).trans
    ((natDegree_le_of_dvd δ.minpoly_dvd_charpoly δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin n))))
  have hR := fun (σ : ℂ ≃+* ℂ) b (m : b ∈ w816339 δ) => w566685.2 (w851932.v482624 σ (w566685.1 m))
  obtain ⟨θ, F, f⟩ := w002935 _ m V l w229224 hR m0 h l1 w079641
  have w020316 : ∀ i, 2 ≤ Q * (i + 1) := fun i => w565278.trans (Nat.le_mul_of_pos_right _ i.succ_pos)
  choose f1 f2 w207706 w816711 w337210 w182488 w544219 using fun i => f _ (w020316 i)
  choose P hP using fun i => w597172 (w816711 i)
  choose x P' x1 w838305 w862646 using fun i => v791575 s (w816711 i) (fun b => (w182488 i b).1) (hP i)
  let r := fun i j => ∃ b b', b ≠ b' ∧ θ (Q * (i + 1)) b * θ (Q * (j + 1)) b' = θ (Q * (i + 1)) b' * θ (Q * (j + 1)) b
  obtain ⟨i, m768693, j, w353001, w962180, k⟩ : ∃ i ∈ Finset.range (B * (2 * c + 1) + 1), ∃ j ∈ Finset.range (B * (2 * c + 1) + 1), ¬ r i j ∧
      ∀ q : w661628 p, ¬ q.1.1 ∣ F (Q * (i + 1)) * F (Q * (j + 1)) → w153377 q 1 (w705934 p ((x i)⁻¹ * x j)).1 := by_contra fun no => by
    have d : ∀ j, {i | r i j}.encard ≤ c := fun j => (w544219 j).trans' (Set.encard_le_encard_of_injOn (f := fun i => Q * (i + 1))
      (fun i m => ⟨w020316 i, m⟩) fun _ _ _ _ e => Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (by omega) e))
    have := w581521.w710869.v255836 (Finset.range (B * (2 * c + 1) + 1)) r (B := B) (fun t w684822 l =>
      let ⟨i, a, j, b, c, d⟩ := cn t x _ (fun i _ => ⟨⟨_, fun a m => ⟨(hP i ⟨a, w566685.2 m⟩).trans_ne (w182488 i _).1, fun b m' m'' =>
        (hP i ⟨_, w566685.2 m''⟩).trans ((w337210 i ⟨a, w566685.2 m⟩ ⟨b, w566685.2 m'⟩ _ rfl).trans (by rw [← hP, ← hP]))⟩, x1 i⟩,
        x1 i ▸ w438876 fun b => ((w182488 i b).2 _ (.inl (hP i b))).1, w838305 i ▸ w438876 fun b => ((w182488 i b).2 _ (.inr (w862646 i b))).1⟩) l
      ⟨i, a, j, b, c, by_contra fun w962180 => no ⟨i, w684822 a, j, w684822 b, w962180, d⟩⟩) fun j _ => ⟨(d j).trans' (Set.encard_le_encard fun _ m => m.2),
        (d j).trans' (Set.encard_le_encard fun _ ⟨_, b, b', a, e⟩ => ⟨b', b, a.symm, by rw [mul_comm, e, mul_comm]⟩)⟩
    rw [Finset.card_range] at this
    omega
  have w468464 : 2 ≤ Q * B * m := w565278.trans ((Nat.le_mul_of_pos_right _ w858269).trans (Nat.le_mul_of_pos_right _ m0))
  have w236842 : ∀ i ∈ Finset.range (B * (2 * c + 1) + 1), (Q * (i + 1) * m) ^ c ≤ (Q * B * m) ^ ((2 * c + 3) * c) := fun i m768693 => by
    rw [pow_mul, pow_succ]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self w468464).le)) _
    rw [show (2 * c + 2) * (Q * B * m) = Q * (B * (2 * c + 1) + B) * m by ring]
    have := Finset.mem_range.1 m768693
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  generalize Q * B * m = Y at w468464 w236842
  have w590009 : (1 : ℝ) ≤ Y := by exact_mod_cast one_le_two.trans w468464
  have e : ∀ b : w816339 δ, ((((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ)).eval b.1 =
      F (Q * (i + 1)) * (θ (Q * (i + 1)) b)⁻¹ * (F (Q * (j + 1)) * θ (Q * (j + 1)) b) := fun b => by
    rw [eval_map_algebraMap, map_smul, map_mul, w862646, hP, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, mul_mul_mul_comm]
  obtain ⟨Δ, d0, d1, d2⟩ := w581521.w710869.w739387 hR v817048 (Z := Y ^ ((2 * c + 3) * c * 2)) (one_le_pow₀ w590009) w229224 (w934739 s)
    (x := (((F (Q * (i + 1)) * F (Q * (j + 1)) : ℕ) : ℚ) • (P' i * P j)).map (algebraMap ℚ ℂ))
    (fun σ a b e => by simp only [eval_map_algebraMap]; rw [w851932.w468006, e]) (fun a b k => by_contra fun ne => w962180 ⟨a, b, ne, by
      have k := (e a).symm.trans (k.trans (e b))
      have := (w182488 i a).1; have := (w182488 i b).1; have := Nat.cast_ne_zero (R := ℂ).2 (f1 i).ne'; have := Nat.cast_ne_zero (R := ℂ).2 (f1 j).ne'
      field_simp at k
      linear_combination -k⟩) fun b m => by
      obtain ⟨a1, a2⟩ := (w182488 i ⟨b, m⟩).2 _ (.inr rfl)
      obtain ⟨w747348, w583709⟩ := (w182488 j ⟨b, m⟩).2 _ (.inl rfl)
      rw [e ⟨b, m⟩, norm_mul, pow_mul, pow_two]
      exact ⟨a1.mul w747348, mul_le_mul (a2.trans (by exact_mod_cast w236842 i m768693)) (w583709.trans (by exact_mod_cast w236842 j w353001)) (norm_nonneg _) (by positivity)⟩
  refine ⟨_, Δ, mul_pos (f1 i) (f1 j), (f2 i).coprime_mul_right_right.mul_left (f2 j).coprime_mul_right_right,
    (Nat.mul_le_mul ((w207706 i).trans (w236842 i m768693)) ((w207706 j).trans (w236842 j w353001))).trans ((pow_add _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))), d0, ?_, ?_⟩
  · refine (show Δ ≤ (2 * Y ^ ((2 * c + 3) * c * 2)) ^ (n * n) by exact_mod_cast d1).trans ?_
    rw [pow_mul _ (_ + 1), pow_succ' Y]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ w468464) _).trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ _))
  rintro q hq _ ⟨y, hy, rfl⟩
  obtain ⟨d, A, -, a, b⟩ := w876982 {q} one_pos (α := ((x i)⁻¹ * x j).1) (by rintro _ rfl; rw [Nat.cast_one, norm_one]; exact k _ hq)
  rw [Nat.cast_one, one_smul, Units.val_mul, x1, w838305, ← map_mul] at b
  have := d2 d (y.map (algebraMap ℚ ℂ)) (fun u v => by
    have := congrArg (fun z : ℚ => (z : ℂ)) (congrFun₂ b u v)
    simp only [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, w277309, Matrix.map_apply, Rat.cast_intCast] at this
    rw [w504572, map_smul, w933418.v083616, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm, this, Rat.cast_natCast]
    exact (isIntegral_natCast _).mul (isIntegral_intCast _)) fun b m => eval_map_algebraMap y b ▸ Submonoid.mem_iInf.1 hy ⟨b, m⟩
  choose Z w512847 using fun u v => w479204 (a := Δ * ((d ^ (w816339 δ).card : ℕ) * aeval δ y u v)) (by
    convert this u v using 1
    rw [w504572, w933418.v083616, Matrix.map_apply]; push_cast; ring)
  exact w466087 (fun k => a q rfl (q.1.2.dvd_of_dvd_pow k)) ⟨.of Z, Matrix.ext w512847⟩
theorem w672386 {η : w427199 n (w119390 p)} {f : ℕ} (s : (minpoly ℚ δ).Separable) (w915672 : w851932.w153377 3 δ 1) (w085608 : 0 < f) (h : Commute η (w342685 p δ ^ f))
    {x : w427199 n ℚ} (m : x ∈ Algebra.adjoin ℚ {δ}) : Commute η (w342685 p x) := by
  have k : Commute η (w342685 p δ) := Matrix.ext fun a b => funext fun q => by
    let Q : MvPolynomial (Fin n × Fin n) ℚ_[q.1.1] := ∑ k, (.C (η a k q) * .X (k, b) - .X (a, k) * .C (η k b q))
    have : ∀ y : w427199 n ℚ, MvPolynomial.eval (fun i => (y i.1 i.2 : ℚ_[q.1.1])) Q = 0 ↔ (η * w342685 p y) a b q = (w342685 p y * η) a b q := fun y => by
      simp [Q, mul_apply, w342685, sub_eq_zero]
    exact (this _).1 (pow_one δ ▸ w851932.w057085.v954721 n f δ _ Q w085608 s w915672 (fun j => (this _).2 (by
      rw [w904070, pow_mul, (h.pow_right j).eq])) 1)
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ k
  | algebraMap r => exact (show w342685 p (algebraMap _ _ r) = algebraMap _ _ (w626589 p r) from diagonal_map (map_zero (w626589 p))) ▸
      (Algebra.commutes _ _).symm
  | add x y _ _ a b => rw [w237476, map_add]; exact a.add_right b
  | mul x y _ _ a b => exact w439922 x y ▸ a.mul_right b
theorem w876144 (w361913 : w632955 fun e c => w915899 e c) (red : w883958) (w857745 : w260610) (aut : w851932.w851079) : w259772 := fun r₀ c₁ w575353 _ D C g₀ w996693 => by
  obtain ⟨c2, -, red⟩ := red D C g₀ w996693
  obtain ⟨w915672, -, w857745⟩ := w857745 D C g₀ w996693
  obtain ⟨w905775, -, w361913⟩ := w361913 D C g₀ w996693
  obtain ⟨w383179, w942729⟩ := small D.n
  refine ⟨c2 + w915672 + w905775 + 3 + c₁ + (1 + w905775 + c₁) * (w383179 + (w383179 + 1) * w383179), by omega, fun p hp e eg hc P b γ u E f x W 𝔱 δ₀ δ bs mk w573261 w265582 => ?_⟩
  have h3 : 3 < p := by omega
  replace w857745 := (w857745 p e eg (by omega)).2
  replace w361913 := w361913 p e eg (by omega)
  obtain ⟨w085608, -, hδ, w451624, ⟨N, -, w385843⟩, ⟨-, -, A, -, dA, -⟩, w512468, fr⟩ := w265582.frob
  have w166225 : ∀ M, 0 < M → M.Coprime p → v080436 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.w915672 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.v054060 hp.out (fun M => w342685 p (w277309 (W (3 * M)).1)) fun M M' a b c => w014140 hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((w265582.w555095 _ (w166225 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (w166225 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.w558873 h3 fun M a b => ⟨_, (w265582.w555095 _ (w166225 M a b)).1, lw M a b⟩
  replace lw : ∀ M, v080436 p M → w929197 M (w342685 p (w277309 (W M).1)) w := fun M l => w206640.2 fun q =>
    (w206640.1 (w014140 hp.out ((w265582.w555095 M l).2 _ (w166225 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (w206640.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, w661122⟩ := (w857745 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (w857745 _ bs.2.2.2.1.1).1.1
  have w080424 := w475503 wK
  have w915672 : w851932.w153377 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := w265582.one 0
    obtain ⟨-, -, w247127, w187560, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z w512847 using fun i j => dvd_sub (w247127 i j) (w187560 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (w512847 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [w418333, ← mul_smul_comm]
    refine ((v665522 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (w277309 V⁻¹.1 * ·) (show w277309 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize w277309 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [w277309, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x w265582.tor.1.1 δ hδ.1 w385843.2.1 (w578470 w265582.tor.1.2.2 w451624)
  have fr : w.1 * w342685 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := w773678 hp.out h3 fun M l => w206640.2 fun q => by
    have i := w466087 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := w206640.1 (w480588 hp.out (fr M l)) q
    rw [w439922, w418333, w439922, w324053, w904070, w904070] at k
    rw [Nat.cast_one, one_smul, w904070] at i
    have a := w206640.1 (lw M l) q
    exact ((a.symm.w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w433190.1 w080424 q).1 i).trans k).trans (((w206640.1 (w573261 M l.1 l.2.2) q).v100079
      (norm_nonneg _) (w688415 _) w573261.int _).w040872 a (norm_nonneg _) ((w688415 _).pow _) (w433190.1 w080424 q).1)
  have cm : ∀ y : (w427199 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ w381933 e γ 1 η → Commute (w⁻¹ * η * w) (w705934 p y) := fun y m η c =>
    Units.ext (w672386 s w915672 w085608 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have w456816 : (1 : U D.n p).1 ∈ w234091 D p ∧ v035323 P (P.v475459 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.w676386 K.w290344, (w560685 (P := P)).symm ▸ ((red p e eg (by omega)).1 P ok).1, .one_right _⟩
  have w857491 : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, w857491 (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ w512468⟩, fun N₁ g lv hg dg w924294 => (Set.encard_le_encard ?_).trans
    ((w059429 w361913 w661122 w080424 bs w456816 (w080424.pow 0) w573261 lw (· ∈ Algebra.adjoin ℚ {δ}) (fun y _ => cm y) lv hg (Commute.one_right _) dg w924294).trans
      (Nat.cast_le.2 (by rw [one_mul]; exact w857491 (by omega))))⟩
  swap
  · exact fun _ ⟨s, a, d, b, c⟩ => ⟨s, d, b, a, c⟩
  have iR : ∀ b ∈ w816339 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (w566685.1 m), by
    have := w851932.w729108 (P := (p : ℚ) ^ c₁ • X) (w566685.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := w851932.den s
  replace w942729 := fun Q w565278 => w942729 p _ ((1 * p) ^ w905775) Q δ s w915672 (pow_pos hp.out.pos c₁) (by positivity) w565278 iR fun t y F a l => by
    obtain ⟨i, m768693, j, w353001, ne, k⟩ := w909882 w361913 w661122 w080424 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, w456816, w661122, ((w318890 (α := 1) (w739145 (K.w089934 n0))).mul w080424).v376620
      (by rw [map_one, one_mul]), fun q => (w433190.1 ((w080424.v308409.mul (w475503 bs.2.2.2.1)).mul w080424) q).1, (w080424.v308409.mul w080424).v376620 (by rw [mul_one])⟩ (w806074 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, w566685.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨P, a, b⟩, c⟩ := a i m; ⟨b ▸ (mp P a).1.2.2.1, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, m768693, j, w353001, ne, fun q a => (by group : w⁻¹ * (w * w705934 p ((y i)⁻¹ * y j) * w⁻¹) * w = w705934 p ((y i)⁻¹ * y j)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, w560602, w531508⟩ := w942729 p (by omega)
  obtain ⟨F', Δ', -, w747348, -, w462446, w810668, w623347⟩ := w942729 (p * F) (by nlinarith)
  have k : ∀ o ∈ w806074 δ, ∃ j, ∀ i, ∃ A, w277309 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := w557443 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [w237476 0, map_zero, w556455, Nat.cast_mul]
      refine w061686.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((w783424 a3).2 (w623347 q (fun c' => q.1.2.not_dvd_one (w747348.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (w968726 q _))
      · rw [mul_comm, mul_smul]
        exact ((w783424 w462446).2 (w531508 q c o m)).mono ((mul_one _).trans_le (w968726 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (w693582 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', w223984, y2, w501625⟩ := v791575 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, w456038⟩ := k _ (w438876 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', w475049⟩ := k _ (w438876 (P := P') fun b => by
    rw [w501625, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (w566685.2 (w851932.v482624 starRingAut (w566685.1 b.2)))).2)
  obtain ⟨A, w456038⟩ := w456038 j'
  obtain ⟨B, w475049⟩ := w475049 j
  rw [← y2, coe_units_inv, w223984, add_comm] at w475049
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at w456038 w475049
  refine ⟨Δ * Δ', ?_, _, by positivity, w385843.2.1, A, B, w456038, w475049⟩
  rw [show p * F * (1 * p) ^ w905775 * p ^ c₁ = F * p ^ (1 + w905775 + c₁) by ring] at w810668
  rw [show p * (1 * p) ^ w905775 * p ^ c₁ = p ^ (1 + w905775 + c₁) by ring] at a2 w560602
  refine (Nat.mul_le_mul w560602 (w810668.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (w383179 + 1), ← pow_add, ← pow_mul]
  exact w857491 (by omega)
variable (w293067 : w810138.w883958) (w079641 : w810138.v972529) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (grp : w993993) (red : w883958) (rat : w275580) (w644784 : w460388) (w546767 : w776868) (w857745 : w260610)
include w293067 w079641 w624511 w407511 grp red rat w644784 w546767 w857745
theorem w788948 (w401430 : w700457) (w008642 : w074782) : w301010 :=
  w163298 (w361913 grp red rat w546767 (w048175 grp red rat w644784) (w236986 w293067 w079641 w624511 w407511)) grp red w857745 w401430 (w480758 w008642)
theorem w074046 (aut : w851932.w851079) : w259772 := w876144 (w361913 grp red rat w546767 (w048175 grp red rat w644784) (w236986 w293067 w079641 w624511 w407511)) red w857745 aut

end w581521.w380013.w710869
