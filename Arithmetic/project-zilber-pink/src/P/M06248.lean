import P.M93528
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074 w135607 ex w925180)
variable {n l : ℕ} {H : w555103 n l} {Λ : v574918 l} {μ : Fin l → ℤ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {g u : w427199 n R} {Z : w295602 n R}
theorem w801746 : w925180 H μ g ↔ g ∈ w681938 H R (w915899 μ) := forall₂_congr fun i j => imp_congr_left (by
  rw [← sub_neg, ← sub_dotProduct]; exact not_le.symm)
theorem w477719 (φ : R →+* R') (h : IsUnit (2 : R)) : φ.mapMatrix (ex H Z) = ex H fun i => φ (Z i) := by
  have h' : IsUnit (2 : R') := map_ofNat φ 2 ▸ h.map φ
  rw [ex, ex, map_add, map_add, map_one, v011509.w600122, ← v011509.w600122, ← map_pow, ← show φ (Ring.inverse 2) = Ring.inverse 2 from
    h'.mul_left_cancel (by rw [Ring.mul_inverse_cancel _ h', ← map_ofNat φ 2, ← map_mul, Ring.mul_inverse_cancel _ h, map_one])]
  exact congrArg _ (Matrix.ext fun _ _ => map_mul φ _ _)
theorem w032688 (h : w135607 H μ Λ Z) : ad H.L R Z ∈ w681938 H R {v | v ⬝ᵥ μ = -1} := w257354 fun i f => by_contra fun z => f (h i z).1
theorem w796779 {A B : w427199 n R} {a b : ℤ} (h : A ∈ w681938 H R {v | v ⬝ᵥ μ = a}) (k : B ∈ w681938 H R {v | v ⬝ᵥ μ = b}) :
    A * B ∈ w681938 H R {v | v ⬝ᵥ μ = a + b} := w680974 h k fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)
theorem w533717 (γ : w161820 H R) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : u ∈ w938593 H Λ ⊤ (-μ)) : ∃ Z, w135607 H μ Λ Z ∧ u = ex H Z := by
  refine w378753 (P := fun u => ∃ Z, w135607 H μ Λ Z ∧ u = ex H Z) ⟨0, fun _ z => (z rfl).elim, by simp [ex, w611040]⟩
    (fun i _ b a _ => ⟨a • Pi.single i 1, fun j z => ?_, by rw [ex, w758509, smul_pow, smul_smul, x]⟩) ?_ h
  · obtain rfl : j = i := by_contra fun f => z (by simp [f])
    exact ⟨by have := b.2; have := abs_le.1 (c j); rw [dotProduct_neg] at *; omega, b.1⟩
  rintro _ _ ⟨Z, a, rfl⟩ ⟨Z', b, rfl⟩
  refine ⟨Z + Z', fun i z => (em (Z i = 0)).elim (fun f => b i fun f' => z (by simp [f, f'])) (a i), ?_⟩
  have t : ∀ {M : w427199 n R}, M ∈ w681938 H R {v | v ⬝ᵥ μ = -1 + -1 + -1} → M = 0 := fun k => Matrix.ext fun i j => k i j fun f => by
    have := abs_le.1 (c i)
    have := abs_le.1 (c j)
    rw [Set.mem_setOf, sub_dotProduct] at f
    omega
  have t1 := t (w796779 (w796779 (w032688 a) (w032688 b)) (w032688 b))
  have t2 := t (w796779 (w796779 (w032688 a) (w032688 a)) (w032688 b))
  have cm := w343292 (L := H.L) Z Z'
  rw [show ad H.L R Z *ᵥ Z' = 0 from funext fun i => w294660 (S' := {v | v ⬝ᵥ μ = -1}) (S'' := {v | v ⬝ᵥ μ = -1 + -1}) (w032688 a)
    (fun j f => by_contra fun z => f (b j z).1) (fun v p w q => (add_dotProduct v w μ).trans (congrArg₂ _ p q)) i fun f => by
      have := abs_le.1 (c i)
      rw [Set.mem_setOf] at f
      omega, w611040, eq_comm, sub_eq_zero] at cm
  have := Ring.mul_inverse_cancel _ γ.two
  simp only [ex, w512220, sq, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ← mul_assoc, t1, t2, ← cm,
    zero_mul, smul_zero, smul_add]
  linear_combination (norm := module) (-this) • (ad H.L R Z * ad H.L R Z')
theorem w181881 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ w247045 H Λ ⊤) : g.map φ ∈ w247045 H Λ ⊤ :=
  let ⟨a, w, b, c⟩ := h; ⟨w147120 φ h2 (fun _ _ => trivial) a, w, fun i j f => (congrArg φ (b i j f)).trans φ.map_zero, c⟩
end
theorem w467639 {K F : Type} [Field K] [Field F] (γ : w207723 H K) (ι : K →+* F) {g : w427199 n K} (h : g.map ι ∈ T H ⊤) : g ∈ T H ⊤ :=
  w486795 (w546576 (Λ := ⊤) γ.d.w739279) (w541907 γ ι (v011509.w202949 h))
theorem low : w380013.w687506 := fun n l H σ => σ.w858857.imp fun c h => ⟨h.1, fun Λ μ b F _ O v d ok k w456038 w475049 => by
  have γ : w207723 H O.toSubring := ⟨(h.2 c le_rfl _ ok.v791575).1, (h.2 c le_rfl _ ok.v791575).2⟩
  have δ := (γ.map (residue _)).d.tow161820
  obtain ⟨M, m, rfl⟩ := v011509.w036939 γ.d.two w456038
  obtain ⟨M', m', e⟩ := w086024 γ.d.tow161820 m
  have s : (residue _).mapMatrix M ∈ w681938 H _ (w915899 μ) := w801746.1 fun i j f => (residue_eq_zero_iff _).2 ((w620971 d _).2 (by
    have := w475049 i j f
    rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val] at this))
  obtain ⟨u, u1, u', w780697, y, w223984, rfl⟩ := γ.x.w497964 γ.d (ν := μ) m' ((isUnit_map_iff (residue _) _).1 (IsUnit.of_mul_eq_one
    (lead H μ ((residue _).mapMatrix M)) (by
      rw [w765631, ← w075229 (.inr (w679883 s).2), ← map_mul, mul_eq_one_comm.1 e, map_one, w881717])))
  have cn : ∀ {y u : w427199 n O.toSubring}, y ∈ G H (w095070 Λ μ) ⊤ → u ∈ w938593 H Λ ⊤ μ → y ∈ w681938 H _ (w915899 μ) ∧ u ∈ w681938 H _ (w915899 μ) :=
    fun p q => ⟨w005267 (w433694 p) fun _ f => f.2.ge, γ.d.tow161820.w140362 q⟩
  obtain ⟨z, w617143, w020316⟩ := w340419 γ.d.tow161820 u1
  obtain ⟨z', w209388, w574720⟩ := w340419 γ.d.tow161820 w780697
  obtain ⟨y', y2, w501625⟩ := w086024 γ.d.tow161820 w223984
  have f : (residue _).mapMatrix z = 1 := sub_eq_zero.1 (w842307 (S := w915899 μ) (sub_mem (by
      rw [← left_inv_eq_right_inv (show y * u' * M * u = 1 from mul_eq_one_comm.1 (by
        rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e])) w020316, map_mul]
      exact w680974 (fun i j f => (congrArg (residue _) (w680974 (cn w223984 w780697).1 (cn w223984 w780697).2 (fun _ p _ q => add_mem p q) i j f)).trans
        (map_zero _)) s fun _ p _ q => add_mem p q) (w310763 (zero_mem (w915899 μ)) _))
    ((w340474 δ).1 (w600969 _ γ.d.two w617143)).2 fun v p q => by
      have : 0 ≤ v ⬝ᵥ μ := p
      have := q.2
      rw [dotProduct_neg] at this
      omega)
  obtain ⟨Z, a, rfl⟩ := w533717 γ.d.tow161820 b u1
  have lo : ∀ {R : Type} [CommRing R] (φ : O.toSubring →+* R), w135607 H μ Λ fun i => φ (Z i) := fun φ i z =>
    a i fun f => z ((congrArg φ f).trans φ.map_zero)
  refine ⟨_, lo O.toSubring.subtype, fun i => ?_, ?_⟩
  · have := congrArg (residue _).mapMatrix w020316
    rw [map_mul, f, mul_one, map_one, w477719 _ γ.d.two, ex, add_assoc, add_eq_left, sq] at this
    rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
    exact (w620971 d _).1 ((residue_eq_zero_iff _).1 (congrFun (δ.inj (w842307 (w032688 (lo _)) ((eq_neg_of_add_eq_zero_left this).symm ▸
      neg_mem (Submodule.smul_mem _ _ (w796779 (w032688 (lo _)) (w032688 (lo _))))) fun v p q => by
        rw [Set.mem_setOf] at p q
        omega)) i))
  rw [← w477719 _ γ.d.two, ← map_mul, left_inv_eq_right_inv (show M * ex H Z * (y * u') = 1 by
    rw [mul_assoc, ← mul_assoc _ y, e]) (w962140 w501625 w574720)]
  exact fun i j f => congrArg Subtype.val (w801746.2 (w680974 (cn y2 w209388).2 (cn y2 w209388).1 fun _ p _ q => add_mem p q) i j f)⟩

theorem v392561 : w380013.w663274 := fun ext _ w962180 lo co s => by
  have σ := s.hH.1
  obtain ⟨ε, c1, ε0, w962180⟩ := w962180 s
  obtain ⟨c2, -, lo⟩ := lo _ _ _ σ
  obtain ⟨w915672, -, co⟩ := co _ _ _ σ
  obtain ⟨c0, -, h0⟩ := σ.w858857
  obtain ⟨d, hd⟩ : ∃ d, d = s.s.N.factorial * ε.factorial := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ by positivity
  obtain ⟨c, w747348, w583709, w462446⟩ : ∃ c, d ∣ c ∧ 2 * d ≤ c ∧ c0 + c1 + c2 + w915672 + 2 * ε < c :=
    ⟨d * (c0 + c1 + c2 + w915672 + 2 * ε + 2), dvd_mul_right _ _, by nlinarith, by nlinarith⟩
  refine ⟨c, by omega, fun p e w410163 hp Λ b ϱ B w698452 tor it w236842 => ?_⟩
  obtain ⟨F, E, w994966⟩ := ext p e ε ε0 (by omega)
  obtain ⟨t, t1, w457498, w575353, r, sz, nn⟩ := w962180 p e w410163 (by omega) F E w994966 Λ ϱ B tor w236842
  subst w410163
  obtain ⟨w579066, w247127, w187560, w850106, w392929⟩ := w994966.base
  have pr := E.w630540.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => w073250 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : w207723 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  have w747542 := w443908 E γ
  have w669129 := (w983202 E γ).map F.subtype
  have φ := w145921 E.w630540.2.1
  have m768693 : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have cc : ∀ g, e.C g = (g.map E.ι).map F.subtype := fun g => Matrix.ext fun _ _ => (w579066 _).symm
  obtain ⟨r1, r2, w080042⟩ := w629621 w561207 w575353
  obtain ⟨t', -, t2⟩ := v011509.w296321 t1
  have w807418 : ∀ j, e.w036862 ϱ j → (w457498⁻¹ * j.map E.ι * w457498).map F.subtype = ϱ⁻¹ * e.C j * ϱ := fun j a => by
    rw [Matrix.map_mul, Matrix.map_mul, left_inv_eq_right_inv (w823280 F.subtype w080042) (r.symm ▸ w962140
      (w629621 w669129.d.tow161820 tor.1).2.1 t2), r, ← cc, ← mul_assoc, mul_assoc t', mul_assoc t', mul_assoc t', w527531 a.2 t1,
      v745273 (mul_eq_one_comm.1 t2)]
  have w277076 : ∀ j, e.w036862 ϱ j → w457498⁻¹ * j.map E.ι * w457498 ∈ T e.H ⊤ := fun j a => w467639 (w983202 E γ) F.subtype ((w807418 j a).symm ▸ a.2)
  have w327731 : ∀ j, e.w036862 ϱ j → j ∈ G e.H Λ ⊤ := fun j a => w541907 (w763547 E γ) E.ι (by
    have := mul_mem (mul_mem w575353 (v011509.w202949 (w277076 j a))) r1
    rwa [mul_assoc w457498⁻¹, v745273 r2, mul_assoc _ w457498, r2, mul_one] at this)
  have bs : b.map E.σ = b := w850106.symm ▸ it.1
  obtain ⟨h, h1, ⟨k, w456038, w475049⟩, s1, s2, w624511, w, n1, y, w223984, y2, w501625⟩ := co Λ p ε _ _ E e.μ b w457498 (by omega) m768693 (by
    have := w698452.2
    rwa [inv_one, one_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← w247127, ← w187560] at this) bs w575353 (w277076 b it) nn
  obtain ⟨h2, h3, h4⟩ := w629621 w513058 h1
  have pp : ∀ j, e.w036862 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → w380013.w047994 E.O E.v (w457498⁻¹ * j.map E.ι * w457498) := by
    intro j a q i i'
    obtain ⟨δ, f⟩ := w358790 (w277076 j a)
    replace q : e.v.ν (δ i - 1 : F) < 1 := by simpa [← w807418 j a, f] using q i
    rw [f, ← diagonal_one, diagonal_sub, diagonal_apply]
    split_ifs
    · rw [div_eq_inv_mul, ← Units.val_inv_eq_inv_val]
      refine (w620971 E.w630540.2.1 ⟨_, (w392929 _).2 q.le⟩).1 fun z => z.exists_right_inv.elim fun x z => ?_
      have : e.v.ν ((δ i - 1 : F) * (x.1 : F)) = e.v.ν 1 := congrArg (fun a : E.O => e.v.ν a.1) z
      rw [map_mul, map_one] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) q ((w392929 _).1 x.2)).ne this
    · simp
  refine ⟨h, ⟨h1, k, w247127 ▸ w456038, 1, one_mem _, by rw [mul_one, ← w187560, ← w850106, w475049]⟩, fun i j => ?_, fun j a q =>
    ⟨_, w247127 ▸ w359530 le_top (s2 j (w327731 j a) (pp j a q)), by rw [mul_assoc, v745273 h3]⟩, ⟨d * (p ^ d - 1),
      Nat.mul_pos d0 (Nat.sub_pos_of_lt (Nat.one_lt_pow d0.ne' pr.one_lt)), (Nat.mul_le_mul (Nat.lt_pow_self pr.one_lt).le
        (Nat.sub_le _ _)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right pr.pos (by omega)),
      mul_dvd_mul (w747348.mul_right _) ((dvd_pow_self _ (by omega)).trans (Finset.dvd_prod_of_mem (fun i => (p ^ i - 1) ^ c)
        (Finset.mem_Icc.2 ⟨d0, by omega⟩))), _, w247127 ▸ w359530 le_top w624511, by rw [v745273 h3, w850106, hd]⟩,
    w344598 w669129 e.v.σ tor.1 (tor.2.2 _ fun a => (e.v.fr a).1) ((hd ▸ dvd_mul_right _ _ : _ ∣ d).trans w747348), fun N => ?_⟩
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show c1 * B + 1 ≤ c * (B + 1) by nlinarith)
    have := w436783.1 (w003185 (pow_mem (natCast_mem E.O.toSubring p) q) (mul_mem (w436783 (M := (p : F) ^ (c1 * B) • w457498).2 sz)
      (w436783 (M := (p : F) • (w457498⁻¹ * h.map E.ι)).2 s1))) i j
    rw [smul_mul_smul_comm, v745273 r2, smul_smul, ← pow_succ, ← pow_add, add_comm, ← hq] at this
    rw [← w247127, ← E.int, map_mul, map_pow, map_natCast]
    exact this
  have w232236 : ∀ a ∈ E.O.toSubring, (E.s : F →+* F) a ∈ E.O.toSubring := fun a => (E.iso a).1.2
  have w743629 : ∀ a : F, E.s (a / E.v) = E.s a / E.v := fun a => by rw [map_div₀, E.w670872.2.1]
  obtain ⟨g1, ⟨k, w456038, w475049⟩, w, n1, y, w223984, y2, q, w087246, w105579⟩ : e.w539019 b N h ∈ G e.H Λ ⊤ ∧ (∃ k ∈ G e.H Λ E.W.toSubring,
      b * (e.w539019 b N h).map E.σ = e.w539019 b N h * (k * e.H.w857491 e.μ E.ϖ)) ∧ ∃ w ∈ w247045 e.H Λ ⊤, ∃ y ∈ G e.H Λ E.O.toSubring,
      w380013.w047994 E.O E.v y ∧ ∃ q, w925180 e.H e.μ q ∧ (e.w539019 b N h).map E.ι * y = w457498 * w * q := by
    induction N with
    | zero => exact ⟨h1, ⟨k, w456038, by rw [← w475049, mul_assoc]; exact (v745273 h3 _).symm⟩, w, (w983202 E γ).d.w049119 n1, y, w223984, y2, _, w501625, by
        rw [mul_assoc _⁻¹]; exact (v745273 (w629621 w561207 (mul_mem w575353 n1.1)).2.1 _).symm⟩
    | succ N ih =>
      obtain ⟨g1, ⟨k, w456038, w475049⟩, w, n1, y, w223984, y2, q, w087246, w105579⟩ := ih
      rw [w380013.Loc.w539019, ← w850106]
      refine ⟨mul_mem (w327731 b it) (w147120 (E.σ : e.K →+* e.K) w513058.two (fun _ _ => trivial) g1),
        ⟨k.map E.σ, w147120 (E.σ : e.K →+* e.K) w513058.two (w785121 E) w456038, by
          rw [mul_assoc, ← w994034, ← Matrix.map_mul, ← Matrix.map_mul, ← w475049]⟩, _, w247045.mul (w247045.mul (w247045.tor (w277076 b it))
          ((w983202 E γ).d.w049119 ⟨w515524 le_top (nn _ (.inl rfl)).1, (nn _ (.inl rfl)).2⟩)) (w181881 (E.s : F →+* F) w561207.two n1),
        y.map E.s, w147120 _ w561207.two w232236 w223984, fun i j => ?_, q.map E.s, fun i j f => (congrArg E.s (w087246 i j f)).trans (map_zero _), ?_⟩
      · have := (E.iso _).1.2 (y2 i j)
        rwa [w743629, Matrix.sub_apply, map_sub, show E.s ((1 : w427199 _ F) i j) = _ from
          w536605 (Matrix.map_one E.s (map_zero _) (map_one _)) i j] at this
      · rw [Matrix.map_mul, w779472, mul_assoc, ← Matrix.map_mul, w105579]
        simp only [Matrix.map_mul, mul_assoc, v745273 r2, RingHom.coe_coe]
  generalize e.w539019 b N h = g at *
  have w570428 := w247045.mul (w247045.tor t1) (w181881 F.subtype w561207.two n1)
  refine ⟨_, w247045.N w669129.d.tow161820 w570428, ?_⟩
  rintro _ a ⟨z, w617143, rfl⟩ ⟨z', w020316, w209388⟩
  rw [← w247127] at w617143 w020316
  obtain ⟨g2, -, w731638⟩ := w629621 w513058 g1
  obtain ⟨w303567, -, w824431⟩ := w629621 w513058 w456038
  obtain ⟨w822701, w372155, w556408⟩ := w629621 w561207 w223984
  have w574720 := w907598 E γ (γ.d.int (v745273 w731638 z ▸ mul_mem g2 a) (v011509.w740360 γ.d.two w617143))
  have w251368 : e.H.w857491 e.μ E.ϖ * z.map E.σ * e.H.w857491 (-e.μ) E.ϖ = k⁻¹ * z * z' := by
    rw [← mul_one (_ * z'), ← w082909 (H := e.H) e.μ E.ϖ, ← mul_assoc, mul_assoc _ z', w187560, ← w209388, ← w187560, ← w850106, Matrix.map_mul,
      Matrix.mul_inv_rev, mul_assoc _ b, ← mul_assoc b, w475049]
    simp only [mul_assoc, v745273 w731638, v745273 w824431, v745273 (w629621 w513058 w617143).2.1]
  obtain ⟨Z, l1, w079641, w166225⟩ := lo Λ e.μ m768693 F E.O E.v E.w630540.2.1 ((w684264 ((u c2 (by omega)).map (w215264 E))).imp fun _ f =>
    ⟨f.1, by simpa [mul_comm] using f.2⟩) _ (mul_mem w822701 w574720) fun i j f => by
      have a1 := w436783.1 ((w084739.1 y2).w391106 (w271482 w747542 w822701) (w271482 w747542 w574720)) i j
      have a2 := (E.int _).2 (mul_mem (v011509.w740360 γ.d.two (w251368 ▸ mul_mem (mul_mem (w359530 le_top w303567) w617143) w020316) i j)
        (((w145921 E.w630540.1).pow (-1 - (e.H.wt i ⬝ᵥ e.μ + e.H.wt j ⬝ᵥ -e.μ))).2 (by rw [dotProduct_neg]; omega)))
      rw [w026891, mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_sub_cancel, map_mul, w012720, map_apply, ← E.w670872.1] at a2
      replace a2 := mul_mem a2 ((φ.pow (ε - 1)).2 (by omega))
      rw [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, show (ε : ℤ) * -1 + (ε - 1) = -1 by ring, _root_.zpow_neg_one,
        Units.val_inv_eq_inv_val, ← div_eq_mul_inv, ← w743629] at a2
      convert sub_mem ((E.iso _).1.1 a2) a1 using 1
      rw [w556408, one_mul, mul_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val, map_apply]
      ring
  refine ⟨fun i => F.subtype (Z i), fun i f => l1 i fun z => f ((congrArg _ z).trans (map_zero _)), fun i => ?_, ?_⟩
  · have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
    have : e.v.ν (F.subtype (Z i / E.v)) ≤ 1 := (w392929 _).1 (w079641 i)
    rw [map_div₀, map_div₀, div_le_one v0] at this
    refine (pow_le_pow_left₀ (e.v.ν.nonneg _) this c).trans ((pow_le_pow_of_le_one v0.le ((w392929 _).1 φ.mem)
      (show ε ≤ c by omega)).trans_eq ?_)
    rw [← map_pow, ← map_pow, E.w630540.2.2.2.1, map_natCast, e.v.hp.2]
  rw [← mul_assoc ϱ, ← r, ← Matrix.map_mul, inv_eq_right_inv (w823280 F.subtype (w629621 w561207 (mul_mem w575353 n1.1)).2.1), cc,
    ← w477719 _ w561207.two, RingHom.mapMatrix_apply, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_mul (f := E.ι),
    ← v745273 w372155 (z.map _), ← mul_assoc (g.map _), w105579, mul_assoc _ q, v745273 (w629621 w561207 (mul_mem w575353 n1.1)).2.2, mul_assoc]
  exact fun i j f => (congrArg F.subtype (w801746.2 (w680974 (w801746.1 w087246) (w801746.1 w166225) fun _ p _ q => add_mem p q) i j f)).trans
    (map_zero _)
end w581521.w476069.w413174
