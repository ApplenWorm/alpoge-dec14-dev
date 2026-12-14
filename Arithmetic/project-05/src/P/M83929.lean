import P.M24306
import P.M40162

section

open w403962.w864268 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

variable {K : w158202} [NumberField K] {A : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem w683817.v372544.w886854 {F : w683817 A e g} {X : v748001 g k _ _}
    (cover : F.v372544 X) :
    ∃ Y : v748001 g (k * 9) _ _, F.v372544 Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • w099752 l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (w340506 (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← w067903 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.w499241, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • w099752 l = _
    rw [smul_comm, mul_smul, w067903 (by decide)]
  · obtain ⟨P, hP⟩ := X.w499241.w643088
    change N.mulVec (w635763 X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (w635763 X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem v527728.w317156 {M : w982096} {ε C Γ} [AddCommGroup C] {X : v748001 g (k * 9) C Γ}
    {Y : w366926 M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : w687479 →+* PadicAlgCl p} {a₀} (h : v527728 ι Y.θ a₀) (t : p ≠ 3)
      (w976298 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • w099752 l) {σ : Γ} {γ : RingAut w687479}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : w762857 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : w882018 (Fin g)}
    (ha : X.map (n ^ 2 • w940000 a) = 0) (move : X.action σ (X.map (w940000 a)) = X.map
      (w940000 a')) (b : v892385 (Fin g) 9) :
    ‖ι (w880829 9 ε Y.θ ((16 * n) • a) b - 1 * w880829 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (w229436 Y.w457948 0).elim fun _ => left_ne_zero_of_mul
  have one := w418408.w651928 (ε := ι) (w418408.w465632 Y.w457948)
  have w730435 (m : ℕ) (x : w882018 (Fin g)) : w940000 (m • x) = m • w940000 x :=
    map_nsmul (AddMonoidHom.mk' w940000 w146870) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : v892385 (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : w680086 b' = w680086 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [w680086, b'] <;> push_cast <;> field_simp
  have tb : X.v414582 b' = w360844 1 (w940000 (w560311 b))
    (w498431 X.Ω) := by
    rw [show w940000 (w560311 b) = w680086 b by
      ext <;> simp [w680086, w940000, w560311], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((w881019 b).1 ⬝ᵥ l.2 - (w881019 b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, w881204, w478646,
      w478646, w844390, w699023]
    push_cast
    ring
  obtain ⟨κ, w456816⟩ : ∃ κ, ∀ x, κ * w498431 X.Ω (w940000 x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← w976298, Y.w457948.w456816, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (w126535 (w560311 b) x) * (Y.θ (x + w560311 b) / Y.θ a₀)
  have v₁ (x) : κ * X.v414582 b' (w940000 x) = e (v x) := by
    rw [tb, w360844, mul_left_comm, ← w146870, w456816, w333700,
      map_mul, Y.w457948.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + w560311 b))
  obtain ⟨G, hG, law⟩ := X.w848908 σ b'
  have value (m : ℕ) (x x' : w882018 (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • w940000 x) = 0)
      (u : X.action σ (X.map (w940000 x)) = X.map (w940000 x')) :
        (σ.1 κ • G + -κ • X.v414582 b') (w940000 ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, w730435 _ x, law m _ _ m₀ hx u, ← w730435]
    simp [sub_eq_add_neg]
  have add (x y : w687479) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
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
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    w024437 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.v907411 (σ.1 κ • G + -κ • X.v414582 b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.w415959 b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.v262091.w099013 (P := P) (κ := κ) X.w499241 (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.w457948.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := w877994 hx
      exact ⟨_, le x, (w456816 x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := w877994 hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := w145018.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [v422919, ← hl, w730435, smul_comm, w067903 (by decide), ← w146870, w456816,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        w877994 (x := (k * 9) • v422919 ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, v422919, smul_inv_smul₀ (by
          positivity), w896139, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • w940000 x) = 0 := by
        rw [hx, smul_comm, v422919, w067903 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [w730435, hx, v422919, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := w940000 ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := w123647 ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← w730435,
          (w145018.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (v748001.w298080 ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [w880829, mul_div_assoc] using this

theorem w683817.v372544.w890162 {F : w683817 A e g} {X : v748001 g k _ _}
    (cover : F.v372544 X) {p : ℕ}
    [Fact p.Prime] {ι : w687479 →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : w115993 K, w762857 ι 1 γ.1 → ∀ (j : ℕ) (P : w620177 A),
      3 ^ j • P = 0 → γ • P = P) {γ : w115993 K}
    (f : w762857 ι 1 γ.1) {N : ℕ} {P : w620177 A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.w886854
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, w976298, hπ⟩ :=
    w552837.w244067 (A := w552837.w209709 A) (j := X.map) ⟨F.dim_eq, X.w499241,
    ⟨fun a z => w467943.2
    (X.integral a z), _, X.ne_zero, fun l hl => (w467943.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := w853522 (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.w670872 τ (v243971 b.le τ) rfl (m • a) (m • a) (h (v243971 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := w723346 e γ.1
  let s : w523151 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.w683870 (σ := s) hσ
  have inj : Function.Injective (w511088.w560990 A (i := algebraMap K w687479) e rfl) :=
    w973172 (w552837.w209709 A) e rfl
  refine w581231 (A := w552837.w209709 A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (w600479 K (w552837.w209709 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : w558530 K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.w069986 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.w069986 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.v305604 t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.w317156 t w976298 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          w653375 (A := w552837.w209709 A)
          (w358375 w600479) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((w765524.w560990 (w552837.w209709 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.w393261 w403962.v227629 w403962.w732699
namespace w595962

private theorem w412042 {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (w232854 ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem w803955 {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine w412042 (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine w412042 U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem w112990 {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (w803955 (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem w080764.w484671 {g p : ℕ} [Fact p.Prime] {ι : w456366 →+* PadicAlgCl p}
    {e : w456366 →+* ℂ} {c c' : ℂ}
    {y y' : v892385 (Fin g) 9 → w456366} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : w080764 ι y) :
    w080764 ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := w906315 ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : w982096} [NumberField K] [NumberField M] {A : w667230 K}
    {e : w456366 →+* ℂ} {ε : ℚ → w456366}
  {g p : ℕ} {X : w366926 M e ε (Fin g)} {π : w882018 (Fin g) →+ w316265 A}
    [Fact p.Prime] {ι : w456366 →+* PadicAlgCl p}

omit [NumberField K] in
theorem w099779 (b : w552837.w054684 A X π) (t : p ≠ 3)
    (all : (∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ (j : ℕ) (P : w316265 A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ (N : ℕ) (P : w316265 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : w558530 K, w171965 ι 1 γ.1 → ∀ P : w316265 A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, v527728 ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (w853522 t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (w232854 ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.w670872 τ (v243971 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (v243971 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.w691979.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := w793211 γ.1 (S ∪ Finset.univ.image fun i => (β i : w456366))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : w171965 ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using w418408.w203729 f k
  refine w112990 (fun n z => (w600479 K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine w581231 m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.w069986 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.w069986 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.w670872 ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.w073952 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : w158202} [NumberField K] {A : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}

theorem w683817.w486358 (F : w683817 A e g) {Ω} {y : v892385 (Fin g) 9 →
    w687479} (k₀ : k ≠ 0)
    (cover : w041200 F.exp.ker Ω k) (rep : v760179 e y (w071700 9 Ω)) (w129731 : w702416 A)
      {w : w745039 K}
    (t : ¬ w267244 w 3) : w145920 A w ↔ ∀ E : w758628 w, w080764 E.e y ∧
      ∀ s : w115993 K, w762857 E.e 1 s.1 →
      ∀ P : w620177 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, w568087, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := w129731 e g F
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨P, hP⟩ := s.w643088
  let j : w340506 (Fin g) →+ w552837.w967473 (w552837.w209709 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (w635763 Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    w552837.w244067 (A := w552837.w209709 A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact w467943.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (w552837.w156334 _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := w467943.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (w552837.w156334 _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩, N₀, hj⟩ hε
  have point (c : v892385 (Fin g) 9) :
    w940000 (w560311 c) = w680086 c := by
      ext <;> simp [w680086, w940000, w560311]
  have value (c) : κ * e (y c) = X.c * e (X.θ (w560311 c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.w457948.w456816 (w560311 c) :)
  have c₀ : X.c ≠ 0 := (w229436 X.w457948 0).elim fun _ => left_ne_zero_of_mul
  have w269440 (E : w758628 w) (m : ℕ) : w267244 w m ↔ E.p ∣ m :=
    (w922753.w522751 ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : w758628 w) : E.p ≠ 3 := fun q => t ((w269440 E 3).2 q.dvd)
  have key (E : w758628 w) := w099779 (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.w890162 (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (w402964 (ne E)).2
    ((h E).1.w484671 w568087 value)⟩ γ f m R fun d => o ((w269440 E m).2 d)⟩
  obtain ⟨three, w599872⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((w269440 E m).1 d)
  exact ⟨((w402964 (ne E)).1 w599872).w484671 c₀ fun a => (value a).symm, three⟩

end w595962

end
