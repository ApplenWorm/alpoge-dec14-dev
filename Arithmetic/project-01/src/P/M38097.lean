import P.M27027
import P.M32347
import P.M72208
import P.M71083
import P.M14614

namespace w595962

open w807688 w242173.K

variable {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem w683817.v372544.w886854 {F : w683817 A e g} {X : v748001 g k _ _} (cover : F.v372544 X) :
    ∃ Y : v748001 g (k * 9) _ _, F.v372544 Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • w502884 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← w067903 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.w499241, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • w502884 l = _
    rw [smul_comm, mul_smul, w067903 (by decide)]
  · obtain ⟨P, hP⟩ := X.w499241.w867373
    change N.mulVec (w443008 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (w443008 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open w123946 w892023 w357067 in
theorem v527728.w317156 {M : w217432.w870640} {ε C Γ} [AddCommGroup C] {X : v748001 g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} {a₀} (h : v527728 ι Y.θ a₀) (t : p ≠ 3) (w976298 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • w502884 l) {σ : Γ} {γ : RingAut w340002} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : w963085 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : w811617 (Fin g)}
    (ha : X.map (n ^ 2 • v382633 a) = 0) (move : X.action σ (X.map (v382633 a)) = X.map (v382633 a')) (b : w529675 (Fin g) 9) :
    ‖ι (w972854 9 ε Y.θ ((16 * n) • a) b - 1 * w972854 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (w335630 Y.w457948 0).elim fun _ => left_ne_zero_of_mul
  have one := K.w295732 (ε := ι) (K.w869264 Y.w457948)
  have w730435 (m : ℕ) (x : w811617 (Fin g)) : v382633 (m • x) = m • v382633 x := map_nsmul (AddMonoidHom.mk' v382633 w715514) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : w529675 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : v749107 b' = v749107 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [v749107, b'] <;> push_cast <;> field_simp
  have tb : X.v414582 b' = v159054 1 (v382633 (w837989 b)) (w385834 X.Ω) := by
    rw [show v382633 (w837989 b) = v749107 b by ext <;> simp [v749107, v382633, w837989], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, w561525.w971033, w561525.w370283, w561525.w370283, w561525.w542873, w561525.w319795]
    push_cast
    ring
  obtain ⟨κ, w456816⟩ : ∃ κ, ∀ x, κ * w385834 X.Ω (v382633 x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← w976298, Y.w457948.w456816, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (w419095 (w837989 b) x) * (Y.θ (x + w837989 b) / Y.θ a₀)
  have v₁ (x) : κ * X.v414582 b' (v382633 x) = e (v x) := by
    rw [tb, v159054, mul_left_comm, ← w715514, w456816, w134848, map_mul, Y.w457948.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + w837989 b))
  obtain ⟨G, hG, law⟩ := X.w848908 σ b'
  have value (m : ℕ) (x x' : w811617 (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • v382633 x) = 0)
      (u : X.action σ (X.map (v382633 x)) = X.map (v382633 x')) : (σ.1 κ • G + -κ • X.v414582 b') (v382633 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, w730435 _ x, law m _ _ m₀ hx u, ← w730435]
    simp [sub_eq_add_neg]
  have add (x y : w340002) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := w417666 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.v907411 (σ.1 κ • G + -κ • X.v414582 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.w415959 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.v262091.w099013 (P := P) (κ := κ) X.w499241 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.w457948.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := w663529.w831424 hx
      exact ⟨_, le x, (w456816 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := w663529.w831424 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := w663529.w495393.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [v422919, ← hl, w730435, smul_comm, w067903 (by decide), ← w715514, w456816, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := w663529.w831424 (x := (k * 9) • v422919 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, v422919, smul_inv_smul₀ (by positivity), w561525.w586524, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • v382633 x) = 0 := by
        rw [hx, smul_comm, v422919, w067903 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [w730435, hx, v422919, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := v382633 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := w663529.w876982 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← w730435, (w663529.w495393.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (v748001.w298080 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [w972854, mul_div_assoc] using this

open w123946 w892023 w357067 w357067.w664428 w239205.T in
theorem w683817.v372544.w890162 {F : w683817 A e g} {X : v748001 g k _ _} (cover : F.v372544 X) {p : ℕ}
    [Fact p.Prime] {ι : w340002 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : v419327 K, w963085 ι 1 γ.1 → ∀ (j : ℕ) (P : w207321 A), 3 ^ j • P = 0 → γ • P = P) {γ : v419327 K}
    (f : w963085 ι 1 γ.1) {N : ℕ} {P : w207321 A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.w886854
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, w976298, hπ⟩ := w954979 (A := w321856 A) (j := X.map) ⟨F.dim_eq, X.w499241, ⟨fun a z => w118873.2
    (X.integral a z), _, X.ne_zero, fun l hl => (w118873.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := w853522 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.w670872 τ (w217432.v163401 b.le τ) rfl (m • a) (m • a) (h (w217432.v163401 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := w141057 e γ.1
  let s : w807688.v050344 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.w683870 (σ := s) hσ
  have inj : Function.Injective (w300491.map A (i := algebraMap K w340002) e rfl) := v790910.w350878 (w321856 A) e rfl
  refine w581231 (A := w321856 A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (w123946.v490912 K (w321856 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : w217432.v419327 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.w069986 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.w069986 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.v305604 t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.w317156 t w976298 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := v790910.w996960 (A := w321856 A) (v790910.w491231 v490912) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((v790910.w300491.map (w321856 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end w595962
