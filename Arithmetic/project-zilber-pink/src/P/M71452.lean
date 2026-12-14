import P.M48136
import P.M66892
import P.M09230
import P.M76673
import P.M29731
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : v574918 l}

theorem w025030 {F : Type} [Field F] [Finite F] (w733344 : w173176 F) {u : Fˣ} (hu : 16 < orderOf u) (γ : w753623 H F) (δ : w112899 H F) {k : Type} [Field k] (χ : F →+* k)
    {S : Submonoid (w427199 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (hi : H.wt i ≠ 0) {π : w427199 n k} (pc : ∀ y, Commute π (ad H.L k y))
    (pi : π *ᵥ Pi.single i 1 = Pi.single i 1) {w932892 : Set (Fin n)} (w802905 : ∀ b ∈ w932892, π *ᵥ Pi.single b 1 = 0)
    (w538570 : ∀ b, H.wt b ≠ 0 → b ∉ w932892 → π *ᵥ Pi.single b 1 = Pi.single b 1) {g} (hg : g ∈ S)
    (cm : ∀ ν u, H.wt i ⬝ᵥ ν = 0 → (∀ b ∈ w932892, H.wt b ⬝ᵥ ν = 0) → g * H.w857491 ν u = H.w857491 ν u * g)
    {v : w295602 n k} {z : k} (v0 : v ≠ 0) (w165243 : π *ᵥ v = v) (w573381 : χ.mapMatrix g *ᵥ v = z • v) (hz : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  classical
  have γ' := γ.map χ
  have pa : ∀ y, ad H.L k (π *ᵥ y) = π * ad H.L k y := fun y => Matrix.ext_of_mulVec_single fun b => by
    rw [w605519, mulVec_mulVec, ← (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec, w605519 y, mulVec_neg]
  have z0 : ∀ {a a' m ν}, w129986 H a a' m ν → π *ᵥ Pi.single a 1 = Pi.single a 1 → ∀ b ∈ w932892, H.wt b ⬝ᵥ ν = 0 := fun {a a' m ν} c e b f => by
    obtain ⟨q, hq, w145165⟩ := γ'.v229546 (γ'.w255345 c)
    have e1 := pa (Pi.single a 1)
    have e2 := c.w162415 γ'.tow161820 hq (w051010 b)
    rw [e] at e1
    rw [e1, mulVec_mulVec, mul_assoc, ((pc _).mul_right (pc _)).eq, (pc _).eq, ← mulVec_mulVec, ← mulVec_mulVec _ _ π, w802905 b f, mulVec_zero, mulVec_zero,
      mulVec_zero, zero_add] at e2
    exact by_contra fun t => ((v011509.small γ'.tow161820 t (by have := c.w236842 b; omega) (by have := c.w236842 b; omega)).mul w145165).ne_zero (by simpa using congrFun e2 b)
  obtain ⟨j, m, ν, c⟩ := γ.w739279.w672810 hi
  have pj := w538570 j c.v314753 fun f => by have := z0 c pi j f; have := c.w367541; omega
  let A := AddSubgroup.zmultiples (H.wt i)
  have hA : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ A ↔ a = i ∨ a = j) := fun a f => ⟨fun ⟨s, e⟩ => by
    have := c.w236842 a
    rw [← e, smul_dotProduct, c.two, smul_eq_mul] at this
    obtain rfl | rfl | rfl : s = 1 ∨ s = -1 ∨ s = 0 := by omega
    exacts [.inl (H.one _ _ (by simp [← e]) f), .inr (H.one _ _ (by simp [← e, c.v480196]) f), (f (by simp [← e])).elim],
    by rintro (rfl | rfl); exacts [AddSubgroup.mem_zmultiples _, c.v480196 ▸ neg_mem (AddSubgroup.mem_zmultiples _)]⟩
  let B := U H (⊤ : Subring F) (H.wt '' w932892)
  have bi : ∀ {P : w427199 n F → Prop}, P 1 → (∀ b ∈ w932892, ∀ s, P (x H b s)) → (∀ a b, P a → P b → P (a * b)) → ∀ y ∈ B, P y :=
    fun a b d y => v011509.w378753 a (fun e f ⟨q, r, s⟩ t _ => b e (H.one _ _ s.symm f ▸ r) t) d
  have w962180 : ∀ a ∈ G H A ⊤, ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y' := fun a => v011509.w838960 (P := fun a => ∀ y ∈ B, ∃ y' ∈ B, y * a = a * y')
    (fun u _ y f => (v011509.w793776 (v011509.w954821 u⁻¹) f).imp fun y' e => ⟨e.1, by
      rw [← one_mul y, ← v011509.w798973 (H := H) u, mul_assoc _ _ y, e.2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (v011509.w798973 u), mul_one]⟩)
    (fun a f e s _ y t => ⟨y, t, bi (P := fun y => Commute y (x H a s)) (Commute.one_left _) (fun b q r => by
      have e1 := pa (Pi.single a 1)
      have e2 := pa (Pi.single b 1)
      rw [show π *ᵥ Pi.single a 1 = Pi.single a 1 from ((hA a f).1 e).elim (fun t => t ▸ pi) fun t => t ▸ pj] at e1
      rw [w802905 b q, w611040] at e2
      have : Commute (ad H.L k (Pi.single b 1)) (ad H.L k (Pi.single a 1)) := by
        rw [Commute, SemiconjBy, e1, ← mul_assoc, ← (pc _).eq, ← e2, (pc _).eq, mul_assoc, ← e2, mul_zero, zero_mul]
      have := ((Commute.one_right _).add_right (this.smul_right (χ s))).add_right ((this.pow_right 2).smul_right (Ring.inverse 2 * χ s ^ 2))
      refine map_injective χ.injective (show χ.mapMatrix _ = χ.mapMatrix _ from ?_)
      rw [map_mul, map_mul, w124579 _ γ.two, w124579 _ γ.two]
      exact ((Commute.one_left _).add_left (this.smul_left _)).add_left ((this.pow_left 2).smul_left _)) (fun _ _ => Commute.mul_left) y t⟩)
    fun a b p q y f => let ⟨s, s1, s2⟩ := p y f; let ⟨t, t1, t2⟩ := q s s1; ⟨t, t1, by rw [← mul_assoc, s2, mul_assoc, t2, mul_assoc]⟩
  have w222759 : ∀ {a b s t}, b ∈ G H A ⊤ → s ∈ B → t ∈ B → ∃ r ∈ B, a * s * (b * t) = a * b * r := fun {a b s t} w747348 s1 t1 =>
    let ⟨r, r1, r2⟩ := w962180 _ w747348 s s1; ⟨_, mul_mem r1 t1, by rw [mul_assoc, ← mul_assoc s, r2]; simp only [mul_assoc]⟩
  have w504903 := (Subring.topEquiv (R := F)).symm
  have := w504903.isLocalRing
  obtain ⟨Λ', l1, w079641⟩ : ∃ Λ', g ∈ G H Λ' ⊤ ∧ ∀ b ∈ Finset.univ, H.wt b ≠ 0 → H.wt b ∈ Λ' → b ∈ w932892 ∨ b = i ∨ b = j := by
    generalize (Finset.univ : Finset (Fin n)) = s
    refine Finset.induction_on s ⟨Λ, h1 hg, by simp⟩ fun b s _ ⟨Λ', l1, w079641⟩ => ?_
    by_cases f : H.wt b ≠ 0 → b ∈ w932892
    · exact ⟨Λ', l1, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun a _ => .inl (f a), w079641⟩⟩
    obtain ⟨f1, f2⟩ := Classical.not_imp.1 f
    obtain ⟨_, _, η, d⟩ := γ.w739279.w672810 f1
    have dt : ∀ a, H.wt a ⬝ᵥ ((2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) = 2 * H.wt a ⬝ᵥ η - H.wt i ⬝ᵥ η * H.wt a ⬝ᵥ ν := fun a => by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨d1, d2⟩ := d.w236842 i
    refine ⟨_, w413174.w292380 (ν := (2 : ℤ) • η - (H.wt i ⬝ᵥ η) • ν) (γ.map w504903.toRingHom) (δ.map w504903.toRingHom) l1 fun q r t => by_contra fun o => t ?_,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ t => .inr ?_, fun a q r t => w079641 a q r t.1⟩⟩
    · have := congrFun₂ (cm _ u (by rw [dt, c.two]; ring) fun a t => by rw [dt, z0 c pi a t, z0 d (w538570 b f1 f2) a t]; simp) q r
      rw [w555103.w857491, mul_diagonal, diagonal_mul, mul_comm] at this
      refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (orderOf_dvd_sub_iff_zpow_eq_zpow.2 (Units.ext (mul_right_cancel₀ o this)).symm) ?_)
      have := c.w236842 q; have := c.w236842 r; have := d.w236842 q; have := d.w236842 r
      rw [dt, dt]
      generalize H.wt i ⬝ᵥ η = e at *
      interval_cases e <;> omega
    · have t1 := (dt b).symm.trans (v011509.w844146.1 t).2
      have := c.w236842 b
      rw [d.two] at t1
      obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ : H.wt b ⬝ᵥ ν = 2 ∧ H.wt i ⬝ᵥ η = 2 ∨ H.wt b ⬝ᵥ ν = -2 ∧ H.wt i ⬝ᵥ η = -2 := by
        generalize H.wt i ⬝ᵥ η = e at *
        interval_cases e <;> omega
      exacts [.inl (γ.w739279.v477196 c d e1 e2), .inr (γ.w739279.v477196 c.symm d (by simp [e1]) (by simp [c.v480196, e2]))]
  obtain ⟨g, a1, y, w223984, rfl⟩ := v011509.w838960 (P := fun g => ∃ a ∈ G H A ⊤, ∃ y ∈ B, g = a * y)
    (fun t _ => ⟨_, w202949 (v011509.w954821 t), 1, one_mem _, (mul_one _).symm⟩)
    (fun b q r s _ => (w079641 b (Finset.mem_univ b) q r).elim (fun f => ⟨1, one_mem _, _, w676317 q (Set.mem_image_of_mem _ f) trivial, (one_mul _).symm⟩)
      fun f => ⟨_, w808477 q ((hA b q).2 f) trivial, 1, one_mem _, (mul_one _).symm⟩)
    (by rintro _ _ ⟨a, a1, s, s1, rfl⟩ ⟨b, w747348, t, t1, rfl⟩; exact ⟨_, mul_mem a1 w747348, w222759 w747348 s1 t1⟩) l1
  obtain ⟨w, hw⟩ := γ.two
  rw [map_mul, ← mulVec_mulVec, bi (P := fun y => χ.mapMatrix y *ᵥ v = v) (by rw [map_one, one_mulVec]) (fun b q s => by
    have : ad H.L k (Pi.single b 1) *ᵥ v = 0 := by rw [← w165243, mulVec_mulVec, ← (pc _).eq, ← pa, w802905 b q, w611040, zero_mulVec]
    rw [w124579 _ γ.two]
    simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero, one_mulVec])
    (fun a b p q => by rw [map_mul, ← mulVec_mulVec, q, p]) y w223984] at w573381
  obtain ⟨-, r, r1, s1⟩ := w928543 γ δ c hA w733344 (S := ⟨⟨{a | a ∈ G H A ⊤ ∧ ∃ y ∈ B, a * y ∈ S}, fun {a b} ⟨a1, s, s1, s2⟩ ⟨w747348, t, t1, t2⟩ =>
      let ⟨r, r1, r2⟩ := w222759 (a := a) w747348 s1 t1; ⟨mul_mem a1 w747348, r, r1, r2 ▸ mul_mem s2 t2⟩⟩, one_mem _, 1, one_mem _, mul_mem (one_mem S) (one_mem S)⟩)
    (fun _ a => a.1) (fun t a => ⟨w202949 a, 1, one_mem _, mul_mem (h2 a) (one_mem S)⟩) χ ⟨a1, y, w223984, hg⟩ v0 w573381 hz (a / 3)
  obtain ⟨r', -, w080042, -⟩ := γ.w340419 r1
  have e := v011509.w962140 (v011509.w528672 γ.tow161820 hi (a / 3)) w080042
  have := mul_mem (mul_mem (mul_mem (h2 (v011509.w821735 ν w)) s1) (h2 (v011509.w821735 (-ν) w))) (w013448 s1 e (mul_eq_one_comm.1 e))
  rwa [← mul_assoc (H.w857491 ν w), w382173, mul_assoc _ _ r,
    (bi (P := Commute (H.w857491 ν w)) (Commute.one_right _) (fun b q s => by
      rw [Commute, SemiconjBy, w382173, z0 c pi b q, _root_.zpow_zero, Units.val_one, one_mul]) (fun _ _ => Commute.mul_right) r r1).eq,
    mul_assoc (x H i _), mul_assoc r, v011509.w082909, mul_one, mul_assoc, ← mul_assoc r, w080042, one_mul, γ.w843118 hi, c.two, zpow_ofNat, Units.val_pow_eq_pow_val, hw,
    show (2 : F) ^ 2 * (a / 3) + -(a / 3) = a by have := γ.three.ne_zero; field_simp; ring] at this

structure w777908 (p : ℕ) {W : Type} [CommRing W] [IsLocalRing W] (σ : W →+* W) : Prop where
  hp : p.Prime
  reg : IsRegular (p : W)
  max : maximalIdeal W = .span {(p : W)}
  fr : w380013.Lift p σ
theorem w433164 (w644784 : w380013.w460388) {p} (e : w380013.Loc p) : w777908 p e.w836620 :=
  let ⟨⟨_, _, a⟩, b, _, c, _⟩ := w644784.2 p e
  ⟨e.v.hp.1, b.1, a.trans (congrArg (Ideal.span {·}) (Subtype.ext (e.hϖ.trans (by simp)))), c⟩
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
instance w005916 : IsLocalHom (σ.eqLocus (.id W)).subtype := ⟨fun a h => let ⟨b, e⟩ := h.exists_right_inv
  IsUnit.of_mul_eq_one ⟨b, h.mul_left_cancel ((congrArg (· * σ b) a.2.symm).trans (by rw [← map_mul]; exact (congrArg σ e).trans ((map_one σ).trans e.symm)))⟩
    (Subtype.ext e)⟩
instance : IsLocalRing (σ.eqLocus (.id W)) := (σ.eqLocus (.id W)).subtype.domain_isLocalRing
theorem w777908.v163401 (w : w777908 p σ) {a : W} : residue W a = 0 ↔ (p : W) ∣ a := by rw [residue_eq_zero_iff, w.max, Ideal.mem_span_singleton]
theorem w777908.v236714 (w : w777908 p σ) {c : ℕ} (h : c < p) : IsUnit (c.factorial : σ.eqLocus (.id W)) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField W) (w.hp.coprime_factorial_of_lt h)
  refine isUnit_of_map_unit ((residue W).comp (Subring.subtype _)) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue W) p, w.v163401.2 dvd_rfl, mul_zero, zero_add, ← map_natCast ((residue W).comp (σ.eqLocus (.id W)).subtype)] at e
theorem w777908.v375454 (w : w777908 p σ) (j : ℕ) {a : σ.eqLocus (.id W)} (h : (p : W) ^ j ∣ a.1) : (p : σ.eqLocus (.id W)) ^ j ∣ a :=
  let ⟨b, e⟩ := h; ⟨⟨b, (w.reg.pow j).left (by simpa [e] using (a.2 : σ a = a))⟩, Subtype.ext (by simpa using e)⟩
theorem w777908.v116123 [Fact p.Prime] (w : w777908 p σ) : ∃ (ψ : σ.eqLocus (.id W) →+* ZMod p) (χ : ZMod p →+* ResidueField W),
    χ.comp ψ = (residue W).comp (Subring.subtype _) := by
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue W) p).symm.trans (w.v163401.2 dvd_rfl))
  let χ := ZMod.castHom (dvd_refl p) (ResidueField W)
  let e := RingEquiv.ofBijective χ.rangeRestrict ⟨fun _ _ h => χ.injective (congrArg Subtype.val h), χ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (((residue W).comp (Subring.subtype _)).codRestrict _ fun a => (bot_le : ⊥ ≤ χ.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by
      rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub]
      have := w.fr a
      rw [show σ a = a from a.2] at this
      exact w.v163401.2 (Ideal.mem_span_singleton.1 this)))), χ,
    RingHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem w394449 (γ : w753623 H (σ.eqLocus (.id W))) (δ : w112899 H (σ.eqLocus (.id W))) {g : w427199 n W} (hg : g ∈ G H Λ ⊤) (e : g.map σ = g) :
    ∃ g₀ ∈ G H Λ ⊤, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := by
  have γ' := γ.map (Subring.subtype _)
  obtain ⟨g, rfl⟩ : ∃ g₀, (σ.eqLocus (.id W)).subtype.mapMatrix g₀ = g := ⟨of fun a b => ⟨g a b, congrFun₂ e a b⟩, rfl⟩
  obtain ⟨g', e'⟩ := ((isUnit_iff_isUnit_det g).2 (isUnit_of_map_unit (Subring.subtype _) _ (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (γ'.w667625 hg).1))).exists_right_inv
  have s := w923666 _ (Subring.subtype_injective _) (γ'.w484050 hg).2
  exact ⟨g, γ.lift δ (residue _) residue_surjective (v011509.w671812 (γ'.w484050 hg).1) e' s (w691202 e' s)
    (w413174.w541907 ⟨γ.map (residue _), δ.map (residue _)⟩ (ResidueField.map (Subring.subtype _)) (w558780 (residue W) γ'.two hg)), rfl⟩
theorem w777165 (γ : w753623 H (σ.eqLocus (.id W))) {μ g} (hg : g ∈ G H (w095070 ⊤ μ) ⊤) : (σ.eqLocus (.id W)).subtype.mapMatrix g ∈ w556393.w619142 H μ σ :=
  ⟨w558780 _ γ.two hg, Matrix.ext fun a b => (g a b).2⟩
theorem w114593 [IsDomain W] (w : w777908 p σ) (hp : 17 < p) (γ : w753623 H (σ.eqLocus (.id W))) (δ : w112899 H (σ.eqLocus (.id W))) {μ k} {S : Submonoid (w427199 n W)}
    (h1 : ↑S ⊆ w556393.w619142 H μ σ) (h2 : ∀ g ∈ w556393.w619142 H μ σ, w556393.w686899 p k g 1 ∨ g ∈ T H ⊤ → g ∈ S) (h3 : ∀ i, H.wt i ≠ 0 → H.wt i ⬝ᵥ μ = 0 → ∃ h ∈ S, ∃ π,
      w556393.w609625 H π i ∧ (∀ ν (u : Wˣ), w556393.w943703 H π i ν → σ u = u → w556393.w686899 p 1 (h * H.w857491 ν u) (H.w857491 ν u * h)) ∧ ∃ (x : W) (v : _),
        IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : W) ∣ (h *ᵥ v - x • v) j) : ↑S = w556393.w619142 H μ σ := by
  have := Fact.mk w.hp
  obtain ⟨ψ, χ, q⟩ := w.v116123
  let ι := (σ.eqLocus (.id W)).subtype
  have w842588 : Function.Injective (ι.mapMatrix (m := Fin n)) := map_injective (Subring.subtype_injective _)
  have w450000 : ∀ a, ψ a = 0 ↔ (p : W) ∣ ι a := fun a => by rw [← w.v163401, ← map_eq_zero χ]; exact Eq.congr_left (RingHom.congr_fun q a)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have sj := ZMod.ringHom_surjective ψ
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ sj
  have s1 : S.comap ι.mapMatrix ≤ G H (w095070 ⊤ μ) ⊤ := fun g a => let ⟨_, b, d⟩ := w394449 γ δ (h1 a).1 (h1 a).2; w842588 d ▸ b
  have s2 : T H ⊤ ≤ S.comap ι.mapMatrix := fun g a => h2 _ (w777165 γ (w202949 a)) (.inr (w517156 ι a))
  have w624511 := (w194135 ψ sj).trans (Submonoid.monotone_map s2)
  have w886459 : G H (w095070 ⊤ μ) ⊤ ≤ (S.comap ι.mapMatrix).map ψ.mapMatrix := sup_le w624511 (w185369 fun i hi b a _ => by
    obtain ⟨h, a1, π, ⟨p1, p2, w042049⟩, a2, z, v, w617143, ⟨t, w020316⟩, w209388, w574720⟩ := h3 i hi b.2
    obtain ⟨h, -, rfl⟩ := w394449 γ δ (h1 a1).1 (h1 a1).2
    have sg : ∀ b, (residue W).mapMatrix π *ᵥ Pi.single b 1 = residue W ∘ (π *ᵥ Pi.single b 1) := fun b => by ext; simp
    have w432980 : ∀ b : Fin n, residue W ∘ Pi.single b 1 = Pi.single b 1 := fun b => by ext; simp [Pi.single_apply, apply_ite (residue W)]
    refine w025030 (w306800.w020884 p (by omega)) (by rw [hu, Nat.card_eq_fintype_card, ZMod.card_units]; omega) (γ.map ψ) (δ.map ψ) χ (by rintro _ ⟨g, a, rfl⟩; exact w558780 ψ γ.two (s1 a)) w624511 hi (π := (residue W).mapMatrix π)
      (fun y => ?_) (by rw [sg, w042049, w432980]) (w932892 := {b | π *ᵥ Pi.single b 1 = 0}) (fun b f => by rw [sg, f]; ext; simp) (fun b f t => ?_) ⟨h, a1, rfl⟩
      (fun ν u f t => ?_) (v := residue W ∘ v) (z := residue W z) (fun f => (w020316.map (residue W)).ne_zero (congrFun f t)) (by rw [w026011, w209388])
      (funext fun b => ?_) (fun ⟨y, f⟩ => (w617143.map (residue W)).ne_zero (by
        rw [map_sub, map_pow, pow_mul, ← f, ← map_pow, ZMod.pow_card_sub_one_eq_one y.ne_zero, map_one, map_one, sub_self])) a
    · obtain ⟨y, rfl⟩ := (residue_surjective (R := W)).comp_left y
      exact w600122 (H := H) (residue W) y ▸ (p2 y).map (residue W).mapMatrix
    · obtain ⟨y, d, hd, -, -, d2⟩ := (γ.map ι).v675756
      have c1 := v011509.v345744 (g := π) (i := b) (j := b) fun r o => (d2 r b fun u => o (H.one _ _ u.symm f).symm).mul_right_eq_zero.1 (by
        have := congrFun₂ (p2 y).eq r b
        rw [hd, mul_diagonal, diagonal_mul] at this
        linear_combination -this)
      have c2 := congrFun (congrArg (π *ᵥ ·) c1) b
      simp only [mulVec_mulVec, p1, mulVec_smul] at c2
      rw [sg, c1, mul_left_cancel₀ (a := π b b) (fun o => t (show _ = _ by rw [c1, o, zero_smul])) (show π b b * π b b = π b b * 1 by simpa using c2.symm),
        one_smul, w432980]
    · obtain ⟨u, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom ψ sj this u
      have := a2 ν (Units.map (ι : σ.eqLocus (.id W) →* W) u) ⟨f, t⟩ u.1.2
      rw [← w956639, ← map_mul, ← map_mul] at this
      refine (w956639 ψ ν u ▸ sub_eq_zero.1 ?_ : ψ.mapMatrix h * H.w857491 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) = H.w857491 ν (Units.map (ψ : σ.eqLocus (.id W) →* ZMod p) u) * ψ.mapMatrix h)
      rw [← map_mul, ← map_mul, ← map_sub]
      exact Matrix.ext fun r o => (w450000 _).2 (pow_one (p : W) ▸ Ideal.mem_span_singleton.1 (this r o))
    · rw [v817012, q, ← v817012 ι, w026011]
      exact (sub_eq_zero.1 ((map_sub (residue W) _ _).symm.trans (w.v163401.2 (w574720 b)))).trans (map_mul (residue W) z (v b)))
  have w407511 : ∀ j, ∀ g ∈ G H (w095070 ⊤ μ) ⊤, ∃ s ∈ S.comap ι.mapMatrix, w095252 (.span {(p : σ.eqLocus (.id W)) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => exact fun g a => let ⟨s, b, d⟩ := w886459 (w558780 ψ γ.two a); ⟨s, b, fun r o => Ideal.mem_span_singleton.2 (w.v375454 1 ((pow_one (p : W)).symm ▸
        (w450000 _).1 ((map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun₂ d r o).symm))))⟩
    | succ j ih => exact fun g => δ.w405855 (fun ν g => γ.w497964 δ) w.hp (by omega) (fun u => (u.map ψ).ne_zero (by simp)) s1 s2 j ih
  refine h1.antisymm fun g a0 => ?_
  obtain ⟨g, a, rfl⟩ := w394449 γ δ a0.1 a0.2
  obtain ⟨s, b, d⟩ := w407511 k g a
  obtain ⟨s', w747348, w583709, w462446⟩ := γ.w086024 (s1 b)
  rw [← mul_one g, ← w462446, ← mul_assoc, map_mul]
  refine mul_mem (h2 _ (w777165 γ (mul_mem a w747348)) (.inl fun r o => Ideal.mem_span_singleton.2 ?_)) b
  rw [← map_one ι.mapMatrix, ← map_sub]
  have := map_dvd ι ((pow_dvd_pow _ k.le_succ).trans (Ideal.mem_span_singleton.1
    (w862089.2 (by rw [map_mul, w862089.1 d, ← map_mul, w583709]) r o : (g * s' - 1) r o ∈ _)))
  rwa [map_pow, map_natCast] at this
theorem w185933 (w644784 : w380013.w460388) : w556393.w107482 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.w858857
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((w433164 w644784 e).v236714 (by omega))
  exact w114593 (w433164 w644784 e) (by omega) γ δ

end w581521.w476069
