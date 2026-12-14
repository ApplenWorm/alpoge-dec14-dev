import P.M58353
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074)
variable {n l : ℕ} {H : w555103 n l} {Λ : v574918 l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ w457498 t : w427199 n F}
theorem w624473 {O : ValuationSubring F} (γ : w207723 H O.toSubring) (h : ϱ ∈ N H Λ O.toSubring) (e : ϱ * w457498 = 1)
    (a : t ∈ T H O.toSubring) : ϱ * t * w457498 ∈ T H O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨w, m⟩ := w741935 γ h
  have k := mul_mem (mul_mem h.1 (v011509.w202949 a)) (inv_eq_right_inv e ▸ (w629621 δ.tow161820 h.1).1)
  exact δ.tor (w165530 δ.tow161820 k) (w629621 δ.tow161820 k).2.1 ((m.v308409 e).v156606 (m.mul (w115973 a))) fun i => v011509.w740360 γ.d.two k i i
theorem w344598 (γ : w207723 H F) (τ : F ≃+* F) (h : ϱ ∈ G H Λ ⊤) (a : ϱ⁻¹ * ϱ.map τ ∈ N H Λ ⊤) {c : ℕ} (d : n.factorial ∣ c) :
    ϱ⁻¹ * ϱ.map (τ ^ c : F ≃+* F) ∈ T H ⊤ := by
  obtain ⟨h1, h2, -⟩ := w629621 γ.d.tow161820 h
  obtain ⟨a1, w, m, -⟩ := γ.d.w049119 a
  have k := mul_mem h1 (w147120 ((τ ^ c : F ≃+* F) : F →+* F) γ.d.two (fun _ _ => trivial) h)
  refine γ.d.tor (w165530 γ.d.tow161820 k) (w629621 γ.d.tow161820 k).2.1 (fun i j f => w606573 τ h2 m c i j fun z => f (sub_eq_zero.2 ?_))
    fun _ => trivial
  rw [z, Module.End.pow_apply]
  exact Function.IsPeriodicPt.trans_dvd (w443008 H.wt w.injective (fun a => (m.ex γ.d.tow161820 a1 a).imp fun _ => And.left) j) d
variable (E : w193074 p ε K F)
theorem w066715 (j : ℕ) : (∀ a, E.ι ((E.σ ^ j : K ≃+* K) a) = (E.s ^ j : F ≃+* F) (E.ι a)) ∧ (E.s ^ j : F ≃+* F) E.v = E.v ∧
    (∀ a, E.σ a = a → (E.σ ^ j : K ≃+* K) a = a) ∧ ∀ a, (E.s ^ j : F ≃+* F) a = E.s^[j] a := by
  induction j with
  | zero => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    rw [pow_succ', pow_succ', Function.iterate_succ']
    exact ⟨fun a => (E.w670872.1 _).symm.trans (congrArg E.s (ih.1 a)), (congrArg E.s ih.2.1).trans E.w670872.2.1,
      fun a h => (congrArg E.σ (ih.2.2.1 a h)).trans h, fun a => congrArg E.s (ih.2.2.2 a)⟩
theorem v254319 {u : Fˣ} (h : u ∈ E.O.toSubring.toSubmonoid.units) {j : ℕ} (e : (E.s ^ j : F ≃+* F) u = u) :
    E.v⁻¹.1 * (u.1 ^ (p ^ j - 1) - 1) ∈ E.O := by
  have k : ∀ j, ∀ x : E.O, ∃ y : E.O, y.1 = E.s^[j] x ∧ residue E.O y = residue E.O x ^ p ^ j := fun j x => by
    induction j with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ j ih =>
      obtain ⟨y, a, b⟩ := ih
      refine ⟨⟨_, (E.iso _).1.2 y.2⟩, by rw [Function.iterate_succ_apply', ← a], ?_⟩
      rw [pow_succ, pow_mul, ← b, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, w620971 E.w630540.2.1]
      have := ((E.iso _).2.2 y.2).1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this
  obtain ⟨y, a, b⟩ := k j ⟨u.1, h.1⟩
  rw [eq_comm, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, w620971 E.w630540.2.1] at b
  refine (w626910 (A := E.O.toSubring) h).1 ?_
  rw [mul_assoc, sub_mul, pow_sub_one_mul (pow_pos E.w630540.2.2.2.2.1.pos j).ne', one_mul]
  nth_rw 2 [← e]
  rwa [(w066715 E j).2.2.2, ← a]
theorem w815408 (γ : w207723 H E.W.toSubring) {g y b : w427199 n K} {m : ℕ → Fin l → ℤ} (h : ϱ ∈ G H Λ ⊤) (w586492 : g ∈ G H Λ ⊤)
    (a : ϱ⁻¹ * ϱ.map E.s ∈ N H Λ E.O.toSubring) (bs : b.map E.σ = b) (w223984 : g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring)
    (y2 : ϱ⁻¹ * y.map E.ι * ϱ ∈ T H E.O.toSubring) (w501625 : ϱ⁻¹ * y.map E.ι * ϱ * w150603 H (v594492 E m) = ϱ⁻¹ * b.map E.ι * ϱ)
    (pl : ∀ j ∈ G H Λ (⊤ : Subring K), w775528 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 → g⁻¹ * j * g ∈ G H Λ E.W.toSubring)
    {c : ℕ} (hc : c = n.factorial * ε.factorial) : g⁻¹ * g.map (E.σ ^ (c * (p ^ c - 1)) : K ≃+* K) ∈ G H Λ E.W.toSubring := by
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  obtain ⟨r1, r2, w080042⟩ := w629621 w561207 h
  obtain ⟨g1, g2, w731638⟩ := w629621 w513058 w586492
  have cs : ∀ M : w427199 n K, (M.map (E.σ ^ c : K ≃+* K)).map E.ι = (M.map E.ι).map (E.s ^ c : F ≃+* F) := fun M =>
    Matrix.ext fun _ _ => (w066715 E c).1 _
  have fx : ∀ M : w427199 n K, ϱ⁻¹ * M.map E.ι * ϱ ∈ T H ⊤ → (ϱ⁻¹ * M.map E.ι * ϱ).map (E.s ^ c : F ≃+* F) =
      ϱ⁻¹ * (M.map (E.σ ^ c : K ≃+* K)).map E.ι * ϱ := fun M d => by
    have := congrArg (· * (ϱ⁻¹.map (E.s ^ c : F ≃+* F) * ϱ)) (w527531 (w344598 (w983202 E γ) E.s h ⟨w515524 le_top a.1, a.2⟩ (c := c)
      (hc ▸ dvd_mul_right _ _)) (w562119 ((E.s ^ c : F ≃+* F) : F →+* F) (fun _ _ => trivial) d))
    simp only [RingHom.coe_coe, mul_assoc, v745273 (w823280 (E.s ^ c : F ≃+* F) r2), w080042, mul_one] at this
    rw [mul_assoc ϱ⁻¹, ← this, cs]
    simp only [Matrix.map_mul, mul_assoc, v745273 (w823280 (E.s ^ c : F ≃+* F) r2)]
  have z : (E.s ^ c : F ≃+* F) E.ζ = E.ζ := by
    have := NeZero.of_pos E.w630540.2.2.2.2.2
    obtain ⟨i, hi⟩ : E.ζ.1 ∈ Set.range fun i : Fin ε => E.ζ.1 ^ i.1 :=
      ((v418731 E).eq_pow_of_pow_eq_one (v418731 E).1).elim fun i h => ⟨⟨i, h.1⟩, h.2⟩
    rw [(w066715 E c).2.2.2, ← hi]
    exact Function.IsPeriodicPt.trans_dvd (w443008 (fun i : Fin ε => E.ζ.1 ^ i.1) E.s.injective (fun i =>
      ((v418731 E).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_right_comm, (v418731 E).1, one_pow, map_one])).elim
        fun i h => ⟨⟨i, h.1⟩, h.2⟩) i) (hc ▸ dvd_mul_left _ _)
  have w822701 : y.map (E.σ ^ c : K ≃+* K) = y := by
    have := congrArg (·.map (E.s ^ c : F ≃+* F)) w501625
    beta_reduce at this
    rw [Matrix.map_mul, fx y (w424739 y2), fx b (w501625 ▸ mul_mem (w424739 y2) (w954821 _)),
      show b.map (E.σ ^ c : K ≃+* K) = b from Matrix.ext fun i j => (w066715 E c).2.2.1 _ (w536605 bs i j), ← w501625,
      show (w150603 H (v594492 E m)).map (E.s ^ c : F ≃+* F) = w150603 H (v594492 E m) by
        rw [w150603, diagonal_map (map_zero _)]
        simp only [w434506, w476996, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, Units.val_neg, map_neg,
          Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, z, (w066715 E c).2.1]] at this
    exact map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ w080042).mul_left_cancel ((IsUnit.of_mul_eq_one _ r2).mul_right_cancel
      ((IsUnit.of_mul_eq_one _ (w798973 _)).mul_right_cancel this)))
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → ∀ j : ℕ, M.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring := fun a j => by
    induction j with
    | zero => exact a
    | succ j ih => rw [pow_succ']; exact w147120 (E.σ : K →+* K) w513058.two (w785121 E) ih
  have k : ∀ j : ℕ, ∃ u : w427199 n K, g⁻¹ * u * g.map (E.σ ^ j : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * u.map E.ι * ϱ ∈ T H E.O.toSubring ∧ u.map (E.σ ^ c : K ≃+* K) = u := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [mul_one]; exact w731638.symm ▸ one_mem _, by
        rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, w080042]; exact one_mem _, Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      obtain ⟨u, u1, w780697, w991243⟩ := ih
      refine ⟨(y * u).map E.σ, ?_, ?_, ?_⟩
      · convert mul_mem w223984 (w147120 (E.σ : K →+* K) w513058.two (w785121 E) u1) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, v745273 (w823280 E.σ g2), pow_succ']
        rfl
      · convert w624473 (w443908 E γ) a (w962140 w080042 (w823280 E.s r2)) (w562119 (E.s : F →+* F) (fun a => (E.iso a).1.2) (mul_mem y2 w780697)) using 1
        simp only [Matrix.map_mul, mul_assoc, RingHom.coe_coe, v745273 (w823280 E.s r2), w779472]
      · rw [show ((y * u).map E.σ).map (E.σ ^ c : K ≃+* K) = ((y * u).map (E.σ ^ c : K ≃+* K)).map E.σ from
          Matrix.ext fun _ _ => DFunLike.congr_fun ((pow_succ E.σ c).symm.trans (pow_succ' E.σ c)) _,
          Matrix.map_mul (f := (E.σ ^ c : K ≃+* K)), w822701, w991243]
  obtain ⟨u, u1, w780697, w991243⟩ := k c
  have w475049 : ∀ j : ℕ, g⁻¹ * u ^ j * g.map (E.σ ^ (c * j) : K ≃+* K) ∈ G H Λ E.W.toSubring ∧
      ϱ⁻¹ * (u ^ j).map E.ι * ϱ = (ϱ⁻¹ * u.map E.ι * ϱ) ^ j ∧ (u ^ j).map (E.σ ^ c : K ≃+* K) = u ^ j := fun j => by
    induction j with
    | zero => exact ⟨by rw [pow_zero, mul_one]; exact w731638.symm ▸ one_mem _, by
        rw [pow_zero, Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, w080042, pow_zero], Matrix.map_one _ (map_zero _) (map_one _)⟩
    | succ j ih =>
      refine ⟨?_, by rw [pow_succ', pow_succ', ← ih.2.1]; simp only [Matrix.map_mul, mul_assoc, v745273 r2],
        by rw [pow_succ', Matrix.map_mul, w991243, ih.2.2]⟩
      convert mul_mem u1 (sg ih.1 c) using 1
      rw [mul_add_one c, add_comm (c * j), pow_add E.σ]
      simp only [Matrix.map_mul, mul_assoc, v745273 (w823280 (E.σ ^ c : K ≃+* K) g2), pow_succ', ih.2.2]
      rfl
  obtain ⟨w087246, -, w105579⟩ := w629621 w513058 (pl (u ^ (p ^ c - 1)) (pow_mem (w541907 (w763547 E γ) E.ι (by
    have := mul_mem (mul_mem h (v011509.w202949 (w424739 w780697))) r1
    rwa [mul_assoc ϱ⁻¹, v745273 r2, mul_assoc _ ϱ, r2, mul_one] at this)) _) (by
      have f := fx u (w424739 w780697)
      obtain ⟨d, d1, d2⟩ := w468405.1 w780697
      rw [w991243, d2] at f
      rw [(w475049 _).2.1, d2, w150603, diagonal_pow, w775528, ← diagonal_one, diagonal_sub, ← diagonal_smul]
      refine w436783.2 fun i j => ?_
      rw [diagonal_apply]
      split_ifs
      · exact v254319 E (w341480 d1 _) (by simpa [w150603] using w536605 f i i)
      · exact zero_mem _))
  have := mul_mem w087246 (w475049 (p ^ c - 1)).1
  rwa [← v745273 g2 (g.map _), ← mul_assoc _ g, v745273 w105579] at this
theorem v537254 : w380013.w170018 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.w858857
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.w630540.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => w073250 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : w207723 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  have w747542 := w443908 E γ
  obtain ⟨r1, r2, w080042⟩ := w629621 w561207 h
  obtain ⟨w, m, hw, m1, w066881, w894543, ⟨s, s1, w', s2, w624511⟩, g, w586492, ν, hν, ⟨k, w456038, r⟩, y, w223984, y2, w501625⟩ := w665999 E γ
    (w892324 E γ (u c2 (by omega)) (w073250 E (Nat.coprime_of_lt_prime E.w630540.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (v168626 E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, w731638⟩ := w629621 w513058 w586492
  obtain ⟨w475049, w303567, w824431⟩ := w629621 w561207 w456038
  have w321930 := w962140 (w082909 (H := H) ν E.v) w303567
  have r' : ϱ⁻¹ = k⁻¹ * H.w857491 (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ w962140 (w823280 E.ι g2) w321930)
  obtain ⟨t, t1, t2, k₀, w823203, w748634, z, w617143, w020316, w209388⟩ := o097893 E w321930 (w := w) (by
    rwa [r', r, Matrix.map_mul, w873598, mul_assoc, v745273 (w823280 E.ι w731638)] at hw) γ hν w456038 rfl m1 w066881 w894543 (fun i f => f.2) (by omega)
  replace w823203 := w359530 inf_le_left w823203
  obtain ⟨w087246, w105579, w358612⟩ := w629621 w513058 (mul_mem w823203 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := w147120 (E.σ : K →+* K) w513058.two (w785121 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), w775528 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem w087246 (v678372 E γ hν (mul_mem (mul_mem g1 a) w586492) (by
      have := b.w391106 (w271482 w747542 w456038) (w271482 w747542 w475049)
      rw [mul_one, w303567, r', r] at this
      simpa only [w284523, Matrix.map_mul, mul_assoc, v745273 w303567, w303567, mul_one] using this))) (mul_mem w823203 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem w586492 (w515524 le_top (mul_mem w823203 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ w080042).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ w321930).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← w501625, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 w321930, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨w886459, w407511, w215507⟩ := w629621 w561207 (w907598 E γ s1)
  have w550863 : v174850 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem w087246 w223984) (sg (mul_mem (w359530 inf_le_left w748634) s1)), ?_⟩, w436783 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (w084739.1 b), w815408 E γ h h1 (a _ (.inl rfl)) bs ?_ y2 w501625 pl rfl, s.map E.ι,
    ⟨w515524 le_top (w907598 E γ s1), fun j f => (w550863.ex w561207 (w907598 E γ s1) j).imp fun i e => w550863.v345744 f e.1⟩, _,
    mul_mem (mul_mem (w907598 E γ w087246) (w359530 inf_le_left w617143)) (w907598 E γ s1), w084739.2 ?_, ?_⟩
  · rw [← w994034 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.w857491 w624511, v745273 (w573136 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, v745273 (w823280 E.ι w731638), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (w271482 w747542 w475049) (w436783.2 fun i j => ?_)) (w271482 w747542 (w907598 E γ (mul_mem w823203 s1)))
    rw [w555103.w857491, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.w630540.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((w145921 E.w630540.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem w087246 w223984) (sg (mul_mem w823203 s1))
  · have := w020316.w391106 (w271482 w747542 (w907598 E γ w087246)) (w271482 w747542 (w907598 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, w823280 E.ι w358612] at this
  · convert w142278 w550863 w407511 w209388 w624511 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at w105579
    simp only [mul_assoc, v745273 (w823280 E.ι w731638), v745273 (w823280 E.ι w105579)]
end w581521.w476069.w413174
