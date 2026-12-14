import P.M58353
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {Λ : v574918 l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : w427199 n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
variable (H) in
def v139598 (g : w427199 n F) (π : Equiv.Perm (Fin n)) : Prop := ∃ w, v174850 H w g ∧ ∀ j, H.wt (π j) = w (H.wt j) ∧ (H.wt j = 0 → π j = j)
theorem w076965 (γ : w161820 H F) {w} (h : g ∈ G H Λ ⊤) (m : v174850 H w g) : ∃ π, v139598 H g π := by
  choose f hf using fun j => show ∃ i, H.wt i = w (H.wt j) ∧ (H.wt j = 0 → i = j) from (em (H.wt j = 0)).elim
    (fun z => ⟨j, by rw [z, map_zero], fun _ => rfl⟩) fun z => (m.ex γ h j).imp fun _ k => ⟨k.1, fun y => (z y).elim⟩
  refine ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun i j e => ?_), w, m, hf⟩
  have := w.injective ((hf i).1.symm.trans (e ▸ (hf j).1))
  exact (em (H.wt i = 0)).elim (fun z => ((hf i).2 z).symm.trans (e.trans ((hf j).2 (this ▸ z)))) (H.one i j this)
theorem w359113 {π π'} (e : g * g' = 1) (h : v139598 H g π) (h' : v139598 H g π') : π = π' := Equiv.ext fun j => by
  obtain ⟨⟨w, a, b⟩, w', a', b'⟩ := And.intro h h'
  obtain ⟨i, z⟩ := w463425 e j
  refine (em (H.wt j = 0)).elim (fun f => ((b j).2 f).trans ((b' j).2 f).symm) fun f => H.one _ _ ?_
    ((b j).1 ▸ (map_ne_zero_iff w w.injective).2 f)
  rw [(b j).1, (b' j).1, ← not_not.1 (mt (a i j) z), ← not_not.1 (mt (a' i j) z)]
theorem v376252 (σ : Std H) : ∃ D : ℕ, 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (w661674 σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
theorem w853133 {κ β : ℝ} (k : 0 < κ) (b : 0 ≤ β) (f : (Fin l → ℤ) →+ ℝ) (h : ∑ j, a j • H.wt j = 0)
    (c : ∀ j, |a j * κ + f (H.wt j)| ≤ β * κ) (j) : -(n * β) ≤ a j := by
  have e := congrArg f h
  simp only [map_sum, map_zsmul, map_zero] at e
  simp only [zsmul_eq_mul] at e
  have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => sq_le_sq' (abs_le.1 (c j)).1 (abs_le.1 (c j)).2
  rw [Finset.sum_congr rfl fun j _ => show _ = (a j * κ) ^ 2 + f (H.wt j) ^ 2 + 2 * κ * (a j * f (H.wt j)) by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, e, mul_zero, add_zero, Finset.card_fin, nsmul_eq_mul] at this
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 j.pos
  refine le_of_mul_le_mul_right (((neg_mul _ _).trans_le (abs_le_of_sq_le_sq' ?_ (by positivity)).1)) k
  nlinarith [(Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans this, sq_nonneg (f (H.wt j)),
    mul_le_mul_of_nonneg_right n1 (show 0 ≤ n * (β * κ) ^ 2 by positivity)]
variable (O v) in
def w056596 (g : w427199 n F) (j : Fin n) (r : ℤ) : Prop := (∀ i, g i j * (v ^ (-r)).1 ∈ O) ∧ ∃ i, ∃ y ∈ O, g i j * y = (v ^ r).1
theorem w056596.mul (h : w056596 O v g i r) (b : u ∈ O.toSubring.toSubmonoid.units) (e : ∀ c, g' c j = g c i * ((v ^ s).1 * u)) :
    w056596 O v g' j (r + s) := by
  refine ⟨fun c => ?_, h.2.imp fun c ⟨y, p, q⟩ => ⟨y * u⁻¹.1, mul_mem p b.2, ?_⟩⟩
  · convert mul_mem (h.1 c) b.1 using 1
    rw [e, mul_assoc, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, show s + -(r + s) = -r by ring, mul_assoc]
    rfl
  · rw [e, mul_mul_mul_comm, q, Units.mul_inv_cancel_right, _root_.zpow_add, Units.val_mul]
variable (φ : w931262 O v)
include φ
theorem w056596.le (h : w056596 O v g j r) (h' : w056596 O v g j s) : r ≤ s := by
  obtain ⟨i, y, p, q⟩ := h'.2
  have := mul_mem (h.1 i) p
  rw [mul_right_comm, q, ← Units.val_mul, ← _root_.zpow_add] at this
  have := (φ.pow _).1 this
  omega
theorem w800779 {D : ℤ} (e : g * g' = 1) (h : ∀ i, g i j ≠ 0 → ∃ r, ∃ u ∈ O.toSubring.toSubmonoid.units, g i j = (v ^ (D * r)).1 * u) :
    ∃ r, w056596 O v g j (D * r) := by
  classical
  choose! r u a b using h
  obtain ⟨i, m, k⟩ := (Finset.univ.filter (g · j ≠ 0)).exists_min_image (D * r ·) ((w463425 e j).imp fun i z => by simpa using z)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m k
  refine ⟨r i, fun c => (eq_or_ne (g c j) 0).elim (fun z => by simp [z]) fun z => ?_, i, (u i)⁻¹.1, (a i m).2, by
    rw [b i m, Units.mul_inv_cancel_right]⟩
  rw [b c z, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
  exact mul_mem ((φ.pow _).2 (by have := k c z; omega)) (a c z).1
variable (γ : w207723 H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → w056596 O v g j (a j))
include γ h c
theorem w653888 (i0 : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : a i + a j ≤ 0 := by
  have δ := (γ.map O.toSubring.subtype).d.tow161820
  have k := w536605 (mul_nonsing_inv _ γ.d.w825663) i i
  rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_single j (fun b _ f => mul_eq_zero_of_left (by
    have := w392221 (R := O.toSubring) (a := i) (w127874 (H := H) (S := {H.wt b}) rfl) fun z => f (H.one j b
      ((eq_neg_of_add_eq_zero_right e).trans z) (w885192 e i0)).symm
    rwa [mulVec_single_one] at this) _) (by simp)] at k
  have : w825663 H.L F i j * (v ^ (-a i + -a j)).1 ∈ O := by
    rw [← (w165530 δ h).w825663 (w629621 δ h).2.1]
    simp only [Matrix.mul_apply, Finset.sum_mul, transpose_apply, _root_.zpow_add, Units.val_mul]
    refine sum_mem fun x _ => sum_mem fun y _ => ?_
    convert mul_mem (mul_mem ((c i i0).1 y) ((c j (w885192 e i0)).1 x)) (show w825663 H.L F y x ∈ O from intCast_mem _ _) using 1
    ring
  have := mul_mem this ((w825663 H.L O.toSubring)⁻¹ j i).2
  rw [mul_right_comm, show w825663 H.L F i j * _ = 1 from congrArg Subtype.val k, one_mul] at this
  have := (φ.pow _).1 this
  omega
theorem w440315 (z : ∑ j, a j • H.wt j = 0) (τ : F →+* F) (t : ∀ x ∈ O, τ x ∈ O) (b : u ∈ O.toSubring.toSubmonoid.units)
    (f : Units.map τ v = u * v) (m : g⁻¹ * g.map τ ∈ N H Λ ⊤) : g⁻¹ * g.map τ ∈ N H Λ O.toSubring := by
  have δ := (γ.map O.toSubring.subtype).d
  obtain ⟨q, s, s1, w, s2, e⟩ := w112274 φ γ (δ.w049119 m)
  obtain ⟨π, w, s2, w624511⟩ := w076965 δ.tow161820 (w515524 le_top s1) s2
  obtain ⟨w886459, -, w407511⟩ := w629621 δ.tow161820 s1
  have w514042 : ∀ r : ℤ, τ (v ^ r).1 = (v ^ r).1 * (u ^ r).1 := fun r => by
    rw [← Units.val_mul, ← mul_zpow, mul_comm, ← f, ← map_zpow]; rfl
  have k : ∀ j, H.wt j ≠ 0 → a j = a (π j) + H.wt (π j) ⬝ᵥ q := fun j w271445 => by
    have w215507 : ∀ (M : w427199 n F) x, (M * s) x j = M x (π j) * s (π j) j := fun M x => Matrix.mul_apply.trans
      (Finset.sum_eq_single _ (fun y _ k => by rw [s2.v345744 w271445 (w624511 j).1 y k, mul_zero]) (by simp))
    have c1 := (c (π j) ((w624511 j).1 ▸ (map_ne_zero_iff w w.injective).2 w271445)).mul (g' := g.map τ) (j := j) (s := H.wt (π j) ⬝ᵥ q)
      (u := Units.mkOfMulEqOne (s (π j) j) (s⁻¹ j (π j)) (by rw [mul_comm, ← w215507, w407511, one_apply_eq]))
      ⟨v011509.w740360 γ.d.two s1 _ _, v011509.w740360 γ.d.two w886459 _ _⟩ fun x => by
        rw [← v745273 (w629621 δ.tow161820 h).2.1 (g.map τ), e, ← mul_assoc, w215507, w555103.w857491, mul_diagonal, mul_assoc]; rfl
    have c2 : w056596 O v (g.map τ) j (a j) := ⟨fun x => (w626910 (A := O.toSubring) (zpow_mem b (-a j))).1 (by
      rw [mul_assoc, ← w514042, map_apply, ← map_mul]; exact t _ ((c j w271445).1 x)), (c j w271445).2.imp fun x ⟨y, p, q⟩ =>
        ⟨τ y * (u ^ a j)⁻¹.1, mul_mem (t y p) (zpow_mem b _).2, by
          rw [← mul_assoc, map_apply, ← map_mul, q, w514042, Units.mul_inv_cancel_right]⟩⟩
    exact (c2.le φ c1).antisymm (c1.le φ c2)
  have w617143 := congrArg (· ⬝ᵥ q) z
  have w020316 := congrArg (w · ⬝ᵥ q) z
  simp only [map_sum, map_zsmul, map_zero, sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
    ← fun j => (w624511 j).1] at w617143 w020316
  rw [Finset.sum_congr rfl fun j _ => show _ = (fun i => a i * H.wt i ⬝ᵥ q + (H.wt i ⬝ᵥ q) ^ 2) (π j) by
    by_cases y : H.wt j = 0
    · simp [(w624511 j).2 y, y]
    · rw [k j y]; ring, Equiv.sum_comp π fun i => a i * H.wt i ⬝ᵥ q + (H.wt i ⬝ᵥ q) ^ 2, Finset.sum_add_distrib, w617143, zero_add] at w020316
  rw [w661674 γ.d.w739279 w020316, w451870, one_mul] at e
  exact ⟨e ▸ s1, m.2⟩
omit φ γ h c

theorem w225675 : w380013.w876214 := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.w858857
  obtain ⟨D, w109557, hD⟩ := v376252 σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e w410163 hp F E w994966 Λ ϱ B tor w236842 => ?_⟩
  subst w410163
  obtain ⟨-, -, -, -, w392929⟩ := w994966.base
  have pr := E.w630540.2.2.2.2.1
  have u := w073250 E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : w207723 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have w561207 := w983202 E γ
  have w669129 := w561207.map F.subtype
  have δ := w669129.d.tow161820
  have φ := w145921 E.w630540.2.1
  have w408590 : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.v463352 τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ w247045 e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := v011509.w296321 a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact w247045.mul (w247045.tor b) (w247045.mul (w669129.d.w049119 (tor.2.2 τ i)) (w247045.tor (w562119 (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using w463425 (w629621 δ tor.1).2.1
  obtain ⟨t, t1, t2, w823203⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, w954821 fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [w150603, mul_diagonal, hk, w408466]; exact mul_inv_cancel₀ (hr _)
    rw [w150603, mul_diagonal]
    exact mul_mem (al i j) (w341480 (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, w731638⟩ := w629621 δ (mul_mem tor.1 (v011509.w202949 t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.v463352 τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.v463352 τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have w571971 := fun τ : Γ => w408590 t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => w076965 δ (w571971 τ).1 (w571971 τ).2.choose_spec.1
  have w022064 := fun i j => w994966.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => w359113 (w629621 δ (w571971 _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, v745273 (w823280 a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (w823203 i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := w468405.1 (w669129.d.tor (A := ⊤) (w165530 δ (w571971 τ).1) (w629621 δ (w571971 τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (v745273 g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := w536605 f (r (k i)) (k i)
        rwa [map_apply, w150603, mul_diagonal, t2, map_one, one_mul, hk, w408466, eq_comm] at this)
      exact w536605 (f.trans (by rw [w241829, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at w022064
  obtain ⟨g, hg⟩ : ∃ g : w427199 _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (w022064 i j).1⟩, rfl⟩
  have w586492 := w541907 w561207 F.subtype (hg ▸ mul_mem tor.1 (v011509.w202949 t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have w569478 : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => w800779 φ (j := j) (D := D) (w629621 w561207.d.tow161820 w586492).2.1 fun i z => by
    obtain ⟨x, f⟩ := (w022064 i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, w569478, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(w392929 _).2 this.le, (w392929 _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, w277002, w747348, w583709⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → w056596 E.O E.v (g * e.H.w857491 x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [w555103.w857491, mul_diagonal, Units.val_one, mul_one]⟩
  have w969539 := mul_mem w586492 (v011509.w202949 (w821735 x E.v))
  have w748634 := mul_mem t1 (w562119 F.subtype (fun _ _ => trivial) (w821735 (H := e.H) x E.v))
  have w120277 : (g * e.H.w857491 x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.w857491 x E.v = g at w583709 w969539 w120277
  refine ⟨_, w748634, g, w969539, w120277, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := w994966.ext τ m
    obtain ⟨w393090, w002667, -⟩ := w629621 w561207.d.tow161820 w969539
    have := (w247045.N δ (w408590 _ w748634 τ' i)).2
    rw [← w120277, inv_eq_right_inv (w823280 F.subtype w002667), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem w393090 (w147120 (τ : F →+* F) w561207.d.two (fun _ _ => trivial) w969539),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [w440315 φ (w443908 E γ) w969539 w583709 w747348 (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (v184954 E) this,
      w440315 φ (w443908 E γ) w969539 w583709 w747348 (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (w207709 E) (w951289 E) this]
  obtain ⟨y, -, f⟩ := w468405.1 w748634
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * v157470 y (e.H.wt j) := fun i j => (w536605 (w120277.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (w392929 _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, w378349, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (w236842 i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.w630540.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have w253539 : ∀ w, 0 < e.v.ν (v157470 y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨w553964, hl⟩ : ∃ w553964 : (Fin e.l → ℤ) →+ ℝ, ∀ w, w553964 w = Real.log (e.v.ν (v157470 y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (v157470 y w).1)) fun a b => by
    beta_reduce
    rw [w679042, Units.val_mul, map_mul, Real.log_mul (w253539 a).ne' (w253539 b).ne'], fun _ => rfl⟩
  have w450000 := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.w630540.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + w553964 (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (w583709 j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (v157470 y (e.H.wt j)).1 by
      rw [← w569478 (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((w392929 _).1 m)).trans (mul_le_mul_of_nonneg_right (w236842 i j) (w253539 _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (w253539 _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := w853133 (β := B * ε) w450000 (by positivity) w553964 w747348 (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [w277002 i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := w224517 σ i
      have a1 := lo i' (w885192 q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast w653888 φ (w443908 E γ) w969539 w583709 z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 w450000.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((w583709 j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.w630540.2.2.2.1, mul_comm] at this
end w581521.w476069.w413174
