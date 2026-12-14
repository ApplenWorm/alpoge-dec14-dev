import P.M46156

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.Y
open Matrix K A MvPowerSeries IsLocalRing
open w559729 (w179757 w860305 w433939 w939312 w835229 w384863 w318516 v165967 w769529 w449680)
open w990750 hiding w993321
open w933418 (w940399 v159054 v083616 w289150)
variable {D : w063846} {𝒞 : D.v410370} {p N : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {P Q P' Q' : w300491 e} {r : w682062 e.toLoc} {Λ : w476069.v574918 e.l}
theorem w236842 {g : w427199 e.s.N ℂ} {T : w427199 e.s.N e.w.V} (q : w321856 e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := v863990 (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (v387606 (p := p)).pos) _), mul_one] at this
theorem v485831 {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ v527400 (e := e.toLoc))
  have z : t ≠ 0 := fun z => (v387606 (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.w285451 t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem v537254 (E : w199358 e) (w603763 : w300258) {w005201 : w431382} (w356495 : w384032 w005201 e.toLoc) {w269100 : w594689} (fd : w977862 w269100 e) {w967084 : w167394} (rc : w977862 w967084 e) {w756910 : w531988}
    (w344810 : w977862 w756910 e) {w436895 : w433442} (w794211 : w977862 w436895 e) {w120220 : w711959} (nb : w384032 w120220 e.toLoc) (w597550 : w581521.E.w102596 D) (ψ : w473265 e) (𝔟 : w691908 r N)
    (st : 𝔟.v568754 P' Q') (w117922 : P'.a ∈ w784683 D p 3) (w634411 : Q'.a ∈ w784683 D p 3) (Δ : v930162 Λ P) (Δ' : v930162 Λ Q) (w190416 : v035323 P P') (w600159 : v035323 Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (w684781 r.φ₁ 𝔟.G 𝔟.Γ N)) (w131157 : w313887 (2 * N) Λ (w684781 r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : w413510 Δ.m e.W →+* w413510 1 e.W} {w005195 : w413510 Δ'.m e.W →+* w413510 1 e.W} {κ κ'} (a : w231902 e.H Λ κ) (a' : w231902 e.H Λ κ') (f' : w925180 e.H e.μ κ')
    (w535702 : w313887 0 Λ κ) (w792915 : w313887 0 Λ κ') (m : v974137 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : v974137 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp w005195)) (t : w854281 Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : w854281 Δ'.c r Q' (e.w539019 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (w005195.comp Δ'.F) (κ' * Δ'.k.map w005195)) {j n : ℕ}
    (w613781 : r.w875754 Λ j (w684781 r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : w544874 p (Ideal.span {u}) π)
    (w139685 : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.w820043 (2 * j) t ev) :
    ∃ U U' ev w521630 g, Δ.w662836 (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.w662836 (p ^ (-1 / n : ℝ)) U' w521630 g ∧ w737117 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.v371353
  obtain ⟨s, s1, s0, s2, w624511, w886459⟩ := v485831 (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := w139685 s s2 (w886459 _ l)
  rw [← w624511]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have w942729 : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.v269580.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : w413510 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have w136914 : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, w136914, ← v.2.2.2 (r.w857491.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.w857491.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (w136914 _)).trans (v.2.2.1 x _)
  have n : v974137 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := w305471 w603763 v387606 E.v204373 (w271016 E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have w415404 : w367192 (ev.comp i) := ⟨fun b => (iX b).symm ▸ w942729, e.K.subtype, iC.symm ▸ rfl⟩
  have w256619 : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [w136914]; exact (congrArg (π.1 * · ^ j) r.w857491.2.2.symm).trans w256619),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have w871141 : ∀ {P : w300491 e} (Δ : v930162 Λ P), Δ.c ∈ e.𝒜 3 ∧ w231902 e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.w332229.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, w617143, w020316, w209388⟩ := id w613781
  obtain ⟨w564961, Y, w457948, ty, fl⟩ := w057840 (E.K Λ) Δ'.ok.1 pd (i.comp w005195) (Z := fun b => ⟨_, mono (by omega) (w209388 b)⟩) (w179757 a' i) (w384863 f' i)
    (fun b w => w617143 b fun z => w (Subtype.ext (by simp [z]))) (Γ := (w684781 r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).w113447 _ _ pd.2.2.1 pd.2.2.2.1).w477719]
      convert w020316
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) w256619)
      · rw [← hi]; rfl : w925180 e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨w223984, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd w457948).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (v014755 (w871141 Δ').1) (w871141 Δ').2 (w632731 E nb Δ' _) pd w457948 ty
  have lv := fun M q U U' F F' => v538031 (M := M) E w603763 w356495 fd rc w344810 w794211 ψ 𝔟 q st w117922 w634411 (w871141 Δ).1 (w871141 Δ').1 ⟨⟨w071384 pr.wn.1, w071384 pr.wn.2⟩, w689350 pr.up, pr.w067924⟩
    t t' ⟨Z, fun b w => ⟨(w617143 b w).1, trivial⟩, w020316, w209388⟩ le_rfl hi hu hπ pd (fun w => w457948 (Δ'.F w)) (fun _ => w803677 ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', w196526⟩ := pr.up.2.1
  generalize w684781 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, w586492, q0⟩ := (w131157.mul w535702) _ w415404
  obtain ⟨g₂, g2, w105579⟩ := w792915 _ w415404
  rw [pow_zero, one_smul] at w105579
  have g1 := mul_mem (mul_mem (w226929 E (w179757 w223984 ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 w942729 (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← v881710 ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (w067874 e.hH.1 g2).1) w586492
  have w087246 : w321856 e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (w321856 e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← w105579, w769529 (w433939 (w179757 a' i))]
    exact congrArg₂ (_ * · * ·) (w769529 (w433939 (w179757 (w179757 a' i) ev)) _) q0
  generalize w321856 e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 w087246
  have w884060 := (isUnit_iff_isUnit_det _).1 (w067874 e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (v387606 (p := p)).ne_zero)
  have w358612 : w321856 e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (w321856 e _) w884060, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← w087246, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (w433939 a), w196526, w104684, v881710, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (w433939 (w179757 a' i)), v754230 w223984, w104684, v881710, smul_smul, ← pow_add, ← two_mul]
    exact (w104684 _ _ _).trans (by rw [v881710]; simp)
  have e2 : (Δ'.k.map w564961)⁻¹ * Y * Δ'.k.map (i.comp w005195) * ((κ' * Δ'.k.map w005195)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map w564961)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, w769529 (w433939 a'), w769529 (w433939 (w179757 (w871141 Δ').2 w005195))]
    rw [show (Δ'.k.map w005195).map i = Δ'.k.map (i.comp w005195) from rfl, mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 (w871141 Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : v974137 (Ideal.span {s}) (e.ι.comp (constantCoeff.comp w005195)) (ev.comp w564961) := w141780 (fun w => n (w005195 w)) (w445489 ev w457948 n')
  have c1 := w107965 E s2 sp (ε := ev.comp (i.comp ξ)) (w141780 (w445489 e.ι m pm) fun w => n (ξ w))
  have c2 := w107965 E s2 sp (w141780 (w445489 e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, w737203, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := w496615 h3 (P := P') (w373776 (w871141 Δ).1 (by rw [← w₀]; exact w307845) w117922 w737203) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (w078764.1 (v864520 s2 fun w => n (ξ (Δ.F w)))) (1 * w321856 e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, w780697⟩ := w496615 h3 (P := Q') (w373776 (w871141 Δ').1 (by rw [← w₁]; exact w307845) w634411 o₁) (x' := ev.comp (w564961.comp Δ'.F))
    (w078764.1 (v864520 s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * w321856 e (Δ'.k.map (ev.comp w564961)))
  obtain ⟨y, b, F, e1, w456038, w802905⟩ := w506488 u1
  obtain ⟨y', b', F', w791086, w475049, w538570⟩ := w506488 w780697
  replace lv := fun M q => lv M q _ _ _ _ (w318516 (v165967 (w384863 Δ'.iso.2.1 _) (w433939 (w179757 (w871141 Δ').2 _))) (w318516 fl (w384863 f1 i))) v n n'
    (w374367 r1 e1) (w374367 r2 w791086) w456038 w475049 w802905 w538570
  obtain ⟨α, hk, w680947, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨w436521 h3 w190416 (w374367 r1 e1), c1.1, c1.2, s2, one_mem _, w400288 u1 e1⟩,
    ⟨w436521 h3 w600159 (w374367 r2 w791086), c2.1, c2.2, s2, (w067874 e.hH.1 g1).1, w400288 w780697 w791086⟩, ⟨α, hk, w680947, w072121 h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨w236842 w358612 b b', (nonsing_inv_nonsing_inv _ w884060).symm ▸ w236842 w087246 b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [w484073 w597550 (Δ'.c.fr _ _ _ w538570).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact w125699 (w218201 (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp w564961) = (Δ'.k.map w564961).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (w433939 (w179757 (w871141 Δ').2 _)), Matrix.map_mul, map_mul, w087246, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ w884060, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem w077422 (ty : w090124) (nat : w670887) (w656176 : w366161) (fb : w920562) (w109143 : w476069.w781405) (w644784 : w460388) (red : w883958) (w603763 : w300258) (w005201 : w431382) (w120220 : w711959)
    (w348426 : w875007) (w754461 : w513712) (den : w759304) (w520074 : w834877) (w763651 : w937554) (w269100 : w594689) (w436895 : w433442) (w967084 : w167394) (w756910 : w531988) (w754151 : w397094)
    (w430035 : w230509) : w511265 := fun D 𝒞 g w996693 => by
  obtain ⟨c0, -, w754461⟩ := w754461 g.tow681938
  obtain ⟨c1, -, den⟩ := den c0 g.tow681938
  obtain ⟨c2, -, E⟩ := w568829 ty nat w656176 fb w109143 w644784 red D 𝒞 g w996693
  obtain ⟨w915672, -, w962180⟩ := w042884 ty nat w656176 fb w109143 w644784 red D 𝒞 g w996693
  obtain ⟨w905775, -, w356495⟩ := w005201 _ _ g.H g.hH.1
  obtain ⟨w383179, -, nb⟩ := w120220 _ _ g.H g.hH.1
  obtain ⟨w550517, -, w348426⟩ := w348426 _ _ g.H g.hH.1
  obtain ⟨w548892, -, w520074⟩ := w520074 g.tow681938
  obtain ⟨w421463, -, fd⟩ := w269100 D 𝒞 g w996693
  obtain ⟨w858088, -, w794211⟩ := w436895 D 𝒞 g w996693
  obtain ⟨w032096, -, rc⟩ := w967084 D 𝒞 g w996693
  obtain ⟨w246440, -, w344810⟩ := w756910 D 𝒞 g w996693
  obtain ⟨cd, -, w754151⟩ := w754151 D 𝒞 g w996693
  obtain ⟨ce, -, w430035⟩ := w430035 D 𝒞 g w996693
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + w421463 + w858088 + w032096 + w246440 + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, w570428, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨w419095, w962180⟩ := w962180 p e rfl (by omega)
  replace w419095 := fun P Q n => (w419095 P Q n).1
  replace w356495 : w384032 w005201 e.toLoc := fun Λ => w356495 Λ p e.μ v387606 (by omega) (w990750.w569586 e.tow681938)
  replace nb : w384032 w120220 e.toLoc := fun Λ => nb Λ p e.μ v387606 (by omega) (w990750.w569586 e.tow681938)
  replace w348426 := w348426 Λ p e.μ v387606 (by omega) (w990750.w569586 e.tow681938)
  obtain ⟨⟨k₁, w456038, -, m1⟩, ⟨k₂, w475049, -, w066881⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((w962180 _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((w962180 _ _ _ w066881).2.2.2.2.1 _ _ _ mQ).1 w570428
  obtain ⟨a1, -, a3⟩ := w754461 p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, w303567, _, w'⟩ := a1 h' x'
  obtain ⟨-, w624511, w⟩ := w332229 E w603763 w419095 Δ m
  have w886459 : e.w660190 𝔞.h' (h' * k₃) := w063916 (w032466 sl) ⟨k₃, w476069.w359530 le_top w303567, rfl⟩
  obtain ⟨G, G', Γ, w974190, d1, d2⟩ := a3 N _ _ _ _ x w w' (v115716 E 𝔞.ok (w063916 (w063916 (w032466 w624511) s1) (w032466 ⟨k₁, w456038, rfl⟩)) w886459)
  obtain ⟨j, w613781, w723868⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ w974190
  obtain ⟨_, _, γ, w, w', q, w086527, ar, -⟩ := id w974190
  obtain ⟨pr, rfl, rfl, -⟩ := (w348426 _ _ N _ _ _ E.v204373 w086527).2.2 1 _ _ _ _ r.w857491.1 ar
  have w634831 := (w348426 _ _ N _ _ _ (w603763 p 1 _ _ v387606 E.v204373 (w271016 E)).2.2.1 pr).1
  have w₃ := w741754 (N := N) (w830067 x) w'
  rw [v817012 _ (w664998 (v337716 w603763 v387606 r.w857491.1) N)] at w₃
  obtain ⟨ξ, κ, P', w747348, -, w462446, w810668, w623347, w355749, w331617, t⟩ := w854152 (r := r) E w603763 nb w356495 w419095 Δ m w624511 pr.wn.1 w
  obtain ⟨w005195, κ', Q', f1, f2, w207706, w816711, w337210, w182488, w544219, t'⟩ := w854152 (r := r) E w603763 nb w356495 w419095 Δ' mQ
    (w063916 (w063916 (w032466 s2) (w032466 ⟨k₂, w475049, rfl⟩)) (w807369 w886459)) w634831.wn.2 w₃
  obtain ⟨𝔟, e1, e2, w694113, st'⟩ := w754151 p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (w419095 _ _ n1) w623347) (E.trans w570428 w337210) w331617
    (w133790 w') w886459 w544219
  obtain ⟨mono, mem, -, ad⟩ := w520074 p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, w139685, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have w131157 := (w279399 E w603763 (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (w211624 (N := N) (γ := γ)
    (mul_mem (w067874 e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (w884060 w'.1)]; rfl))
  rw [← a7, zero_add] at w131157
  have := v537254 (w269100 := w269100) (w967084 := w967084) (w756910 := w756910) (w436895 := w436895) (n := c * p ^ (N + 1)) E w603763 w356495 (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (w344810 p e rfl (by omega)) (w794211 p e rfl (by omega)) nb (w763651 D _ w996693 e.w641148).1 ψ ⟨_, _, _, _, _, _, w679128 w974190⟩
    (w430035 p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 w694113 st') w355749 w182488 Δ Δ' w623347.1 w337210.1 w634831 ((w414988 E w603763 (w830067 x) pr.wn.1 w).w684781 r.w857491.1 w131157)
    w747348 f1 f2 w462446 w207706 w810668 w816711 t t' w613781 (by
      have := w723868 d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (v387606 (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (v387606 (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd w139685
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end w581521.w380013.Y
