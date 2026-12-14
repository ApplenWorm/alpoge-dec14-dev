import P.M53720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w399838.Z.v921748
open w581521 w581521.Z w581521.Z.v921748 Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H w581521.Z.v080436
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.w964983 (w379299 v376252 w731612)
variable {s : ℕ} {w : w779472 s} {D : w063846} {c : w122178 D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma w074350 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma v551004 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma w570428 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma w809400 (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma w888237 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma w539055 (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma w929975 (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (w069397 h).trans_eq (w160126 j R).symm
lemma w588642 {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((w676590 j l).trans_eq (w541192 j k R))
lemma v516306 {F : ℕ → ℕ} (g : w265480 F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := w825178 g ((w069397 h).trans (w599283 (by omega) _))
end
attribute [local irreducible] A
lemma v952775 {F : ℕ → ℕ} (g : w265480 F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (w676590 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := w929975 (v551004 (hs.trans (w214441 1 R)) a1 (hn.trans (w214441 1 R)))
  have w560602 : m ≤ A 3 R := w588642 hm (le_self_add.trans a2)
  have w531508 : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := w069397 (w570428 hk hτ he)
  have w142267 : A 1 R ≤ A 4 R := w599283 (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((w929975 (w074350 (w214441 4 R) (a1.trans w142267) (w588642 h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans w531508).trans w142267))).trans (w014652 g (by omega) R)))
  refine ⟨(g.mono (v516306 g (v551004 (w429721 g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (w429721 g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (w214441 j _)
  have w583709 : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    w929975 (w539055 (Nat.add_le_add (le_add_self.trans (w214441 1 _)) (by omega)) (y 1) (w857491 (by omega) (by omega)))
  have w810668 : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (w929975 (w539055 (by omega) (y 3)
    ((w857491 (w583709.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (w160126 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((w014652 g h _).trans (w429721 (j := 1) g (by omega) _))
  exact (v516306 g (w888237 (up (by omega) (w560602.trans (w676590 3 le_self_add))) (up (by omega) (w531508.trans (w676590 1 le_self_add)))
    (up (by omega) (hj.trans (w929975 (w809400 w810668)))) (up (by omega) (a1.trans (w676590 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (w429721 g (by omega) _)

theorem v678372 (w457948 : v783488.v824674) (cn : w731612) (w467719 : w066017) (w620623 : w496632) (w511271 : w186690) (w499190 : w681056) : w061503 := by
  intro pow wn w127315 tb w636601 D C c F R w779923 w413949 p₁ hp₁ c₁ s X I n₁ w778853 w150549
  obtain ⟨-, sz, k, w049053, w357546⟩ := w413949.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → w328365 (v343061 (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → w427199 D.n ℚ}, w816164 M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (v343061 (C.θ 3) c₁ p ∘ I) ∧ w925012 c z 𝒜 c₀ β (v343061 (C.θ 3) c₁ p ∘ I) ∧
        w931005 c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L w160042 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((v576272 L C).model.ne p hp)
    have b : w328365 (v066965 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [w328365, show (v066965 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (w313224 w160042 c₁ p)]
      exact ⟨bas.1, fun j => ((w499190 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, w085608, hf⟩ := w581521.Z.A.v762676 s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ w748587 w085608
    obtain ⟨e, z, l, r⟩ := w451891 (c := c) w620623 w499190 L w160042 hp p0 h (v.self_of_nhds w748587).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := w413949.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, w059037⟩ := ex hp₁ n₁ w150549 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have w622489 : z (v343061 (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := w059037.2.1 ▸ v1
  obtain ⟨U, w831843, w505221, w807418⟩ := w511271 D 3 _ _ _ three_pos dvd_rfl (w462446 C) c s _ I z c₁ p₁ hp₁ w150549 w059037.1 w059037.2.1 n₁ w059037.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ w831843
  have good : ∀ᶠ w in 𝓝 (v343061 (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.v460018 U p₁) ∧
      w380327 (v343061 (C.θ 3) c₁ p₁) I (fun w => v343061 (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    w059037.1.eventually_analyticAt.and ((w059037.1.continuousAt.eventually (c.op.1.mem_nhds w622489)).and (w505221.eventually_nhds.and (w059037.2.2.ev.and
      (((w717994 w457948 ((w462446 C).w499379 c₁) w059037.1 w622489).continuousAt.eventually_ne (by simpa only [w059037.2.1, v2] using n₁)).and
        (((c.w464246.1 _ w622489).continuousAt.comp w059037.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, w059037.2.1, v2] using w778853.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, w579066⟩, w430843⟩ := ((wn s c.N ρ (fun a w => D.w825404 (g a) (c.pt (z w))) z _
    (fun a => w717994 w457948 (w964983.P.w006277 cn _) w059037.1 w622489) w059037.1 (w423373 w457948 (w462446 C) hp₁ n₁ w059037) fun b h => ind b (w807418 ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨w276667, w622489, w505221, sc, p1, w468464⟩, w579066⟩, w507647⟩ := den w150549.1 (w430843.and ((w562743 analyticAt_const
    (w036606 (g := g) (P := P) (σ := σ) w457948 cn w430843.self_of_nhds.1 w430843.self_of_nhds.2.1)).continuousAt.eventually_ne w579066))
  obtain ⟨p, f670928⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨w223984, w784294⟩ := sc.2.self_of_nhds
  have hp := w929834 w622489
  have w174216 := (c.bij.1 _ w622489).2.symm
  have w518100 := w505221.self_of_nhds
  beta_reduce at w223984 w784294
  rw [f670928] at w223984 w784294 hp w174216 w518100 p1 w468464
  subst w784294
  obtain ⟨y2, bas⟩ := gen w150549 w223984 w507647
  have re := v557380 w223984 y2
  have w059037 : w931005 c (C.θ 3) c₁ p I z := ⟨w276667, w174216, by rw [w380327, w249891, re]; exact sc⟩
  have w638097 : D.v460018 U p₁ = D.v460018 U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h w518100.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h w518100.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p w518100 s ρ ρ' σ P
  rw [w638097] at tb w505221
  obtain ⟨T, hT, t0⟩ := (w462446 C).model.w344779 p hp
  obtain ⟨e, he, u₀, w592866, hs, hu⟩ := w413949.mul
  obtain ⟨m, hm, w127315⟩ := w127315 s ρ
  obtain ⟨q, e', C', q0, hq, w636601⟩ := w636601 D C c F R w779923 w413949 _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := w091031 (c₁ := c₁) w457948 cn (w462446 C) hp hT w127315 tb w636601
  obtain ⟨n1, w570428⟩ := v952775 (X := X) w779923 (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp w507647.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    w049053 he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := w353001 cn w467719 w357546 w592866 hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J w570428
  obtain ⟨M, a, 𝒜, w433119, w511153⟩ := w413949.fin q q0
  obtain ⟨L, w160042⟩ := w433119.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L w160042
  have f1 := w833121 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have w118672 := fun z' (b : w931005 c (C.θ 3) c₁ p I z') γ => w308007 (W := D.v460018 U p) f1
    ((w850824 w581521.Z.A.v762676 w620623 (w462446 C) hp p1 bas w059037 b).fun_comp fun v => c.cd (v089970 γ (c.pt v)))
  have w044465 : ∀ z', w931005 c (C.θ 3) c₁ p I z' → c.pt (z' (v343061 (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.w499190 M, ∀ y ∈ D.X, v376252 D y ^ e * ‖(D.w825404 (w964983.v930430 D δ) y)⁻¹ ^ (2 * e)‖ = v376252 D (v089970 δ y) ^ e := fun δ d y o => by
    obtain ⟨w271445, -, w630743⟩ := w964983.P.w733844 cn (w856118.v905798 d) o
    rw [← w630743, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 w271445), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.w499190 M => (⟨γ, w912113 (v395425 L) γ.2⟩ : D.w499190 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have w586492 := fun γ : D.w499190 M => pow_pos (gp _ (w308752 γ.2 hp)).1 e
  have s1 := (w592866.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (w586492 γ).le) (fun γ => hu p hp ⟨γ, w912113 (v395425 L) γ.2⟩) s1.summable
  obtain ⟨x, x1, w555825⟩ := w727048 h ρ
  obtain ⟨δ, j, hj, nz⟩ := v708981 pow (a := fun γ : D.w499190 M => w780666 c (D.v460018 U p) (w857780 (C.θ 3) g P σ T c₁ n) (w678249 c γ z) (v343061 (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.w825404 (w964983.v930430 D δ⁻¹.1) (v089970 γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * w284578 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) w586492 (fun γ => by
      have := v983668 K J.1 L w160042 w511153 l (A := w739279 s) analyticAt_const x1 (fun j _ => w555825.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show v066965 C M 𝒜 c₀ _ _ = _ from congrFun (w313224 w160042 c₁ _) c₁, w044465 z' b, v343061, div_self p1,
        show of (w739279 s _) = 1 from Matrix.ext fun a b => by simp [w739279, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, w558173 cn (w462446 C) w357546 (w912113 (v395425 L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (w118672 z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [w308007 (z := w678249 c (1 : D.w499190 M) z) (z' := z) f1 ((w276667.continuousAt.eventually (c.op.1.mem_nhds w622489)).mono fun w h =>
        (congrArg c.cd (w964983.P.v834731 _)).trans (c.bij.1 _ h).2), w780666, if_pos w505221, w857780, f670928]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n w579066))
    (fun δ γ => (mu _ δ⁻¹.2 _ (w308752 γ.2 hp)).trans (by rw [← w964983.P.w963817]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.w499190 M => hu p hp ⟨γ, w912113 (v395425 L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj w592866 u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have w915672 := (gp p hp).1.le
      have w905775 : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * v376252 D p) := mul_le_mul c2 ((w413949.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have w383179 := (pow_le_pow_right₀ (w964983.P.v207317 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans w905775) R)
      rw [← mul_assoc, mul_pow] at w383179
      have w550517 := w383179.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one w915672 (gp p hp).2.1 he) (by positivity))
      rw [show v089970 (1 : D.w499190 M).1 p = p from w964983.P.v834731 p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right w550517 (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', w747348⟩ := w146871 J ⟨_, w912113 (v395425 L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, w433119.mono n1, p0, w258717 (w512453 K (ν := fun y => (D.w825404 (w964983.v930430 D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * w284578 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (v089970 δ⁻¹.1 y) * v376252 D (v089970 δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, w747348 y o⟩) j) J' L w160042 w511153 p1 (w570428 _ hj) w620623 w499190 hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((w923878 w457948 cn (w462446 C) n z w a o).mul (((w717994 w457948 (w964983.P.w006277 cn _) a o).inv
      (w964983.P.w733844 cn (w856118.v905798 δ⁻¹.2) (w929834 o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.w499190 M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, w558173 cn (w462446 C) w357546 (w912113 (v395425 L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (w118672 z' b' γ))
    change w780666 _ _ _ (w678249 c γ z') _ = (w780666 _ _ _ (w678249 c γ z') _ * _) ^ _
    unfold w780666
    split_ifs
    · beta_reduce
      rw [(w533329 γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, w044465 z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end w399838.Z.v921748
