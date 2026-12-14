import P.M88712
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

theorem w418041 (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem w619282 (hY : g ∈ w681938 H R (v836415 Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem w064252 (a b) : (1 : w427199 n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem w268102 (γ : w161820 H R) (h : g ∈ w938593 H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ v836415 Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : w427199 n R) a b = 0 from ((w340474 γ).1 h).2 a b f)]; exact w064252 a b
theorem w498626 {y : w295602 n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [w581521.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem w600122 {R' : Type} [CommRing R'] (φ : R →+* R') (y : w295602 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [w581521.ad, Matrix.sum_apply]
theorem w647321 (k) : v201174 H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [v201174]
theorem w463632 (γ : w161820 H R) (k) : ∃ z : w295602 n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.v668078 (w390409 (Pi.single k 1))
  exact ⟨z, fun i e => γ.v928440 (S := {0}) (y := z) (hz ▸ w512823 _) e, by rw [← hz, w647321]⟩
theorem w336012 (γ' : w161820 H A) (k) :
    ∃ z : w295602 n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, w617143, hz⟩ := w463632 γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (w617143 i e), ?_⟩
  rw [← w600122, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem w112899.w754327 (γ' : w112899 H A) (hu : g ∈ w938593 H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).tow161820
  obtain ⟨p, q⟩ := (w340474 γ).1 hu
  refine w418041 (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact w268102 γ hu fun z => w123341 z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := w684264 (γ'.sep a b k hk)
  obtain ⟨z, w617143, w020316, hz⟩ := w336012 γ'.tow161820 k
  have w253539 : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have w223984 : ∀ i, H.wt i ∉ v836415 Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [w253539]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [w020316 s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [w253539]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (w064252 i s)) (w617143 s)
    · rw [w020316 s c, mul_zero]; exact zero_mem _
  have y := w619282 (w257354 w223984) (w498626 y2) ih
  rw [sub_mulVec, one_mulVec, w550753, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem w527531 (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := w468405.1 h
  obtain ⟨v, -, rfl⟩ := w468405.1 h'
  rw [w119666, w119666, mul_comm]
theorem w112899.w202496 (γ' : w112899 H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (w150603 H e i i - 1) = δ)
    (hg : g ∈ w938593 H Λ ⊤ ν) (hz : g' ∈ w938593 H Λ A ν) (f : w150603 H e * g = g' * g * w150603 H e) : H.w857491 ν δ * g * H.w857491 (-ν) δ ∈ w938593 H Λ A ν := by
  have γ := (γ'.map A.subtype).tow161820
  obtain ⟨v, v1, v2⟩ := w793776 (w821735 ν δ) hg
  have pi := w082909 (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((w340474 γ).1 (w087733 hz)).2
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y ∈ w681938 H R (v836415 Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.w857491 ν δ * g' = (1 + δ.1 • Y) * H.w857491 ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ v836415 Λ ν 0
      · exact mul_mem (w910959 hd (by have := c.2; omega)) (sub_mem (w740360 γ'.two (w828747 hz) a b) (w064252 a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [w555103.w857491, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := w527531 (w821735 (H := H) ν δ) (w954821 e)
  have k : w150603 H e * v = (1 + δ.1 • Y) * v * w150603 H e := by
    rw [← mul_one (w150603 H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      w501625, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (w150603 H e), c, ← mul_assoc, mul_assoc _ (H.w857491 ν δ), pi, mul_one]
  refine w935453 γ γ'.tow161820 v1 (γ'.w754327 v1 fun a b hb => w418041 (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ v836415 Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (w123341 s) s.1
    have := w536605 k a b
    rw [w150603, diagonal_apply_eq] at r2
    rw [w150603, diagonal_mul, mul_diagonal, hb, w378349, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (w619282 w223984 y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact w268102 γ v1 s

theorem w777354 : w741524 := fun n l H σ => by
  obtain ⟨c, hc⟩ := w321958 σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.v791575
  have γ := (γ'.map O.toSubring.subtype).tow161820
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, w456038, a3, rfl⟩ := γ'.w451289 (w546576 σ) hg
  obtain ⟨t', w747348, w583709⟩ := w296321 a2
  obtain ⟨u1, w462446, w810668⟩ := w793776 w747348 a1
  obtain ⟨v, w623347, w355749⟩ := w340419 γ w462446
  obtain ⟨k', w331617, w709898⟩ := w086024 γ a3
  obtain ⟨w780697, c2, w915672⟩ := w793776 hη w462446
  have e1 : t' * (u * t * w456038) = u1 * w456038 := by rw [← mul_assoc, ← mul_assoc, w810668, mul_assoc u1, mul_eq_one_comm.1 w583709, mul_one]
  have e2 : v * w780697 * η = w456038 * k * k' := by
    rw [mul_assoc, ← w915672, ← mul_one u1, ← w709898, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, w527531 hη w747348, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 w355749, one_mul]
  obtain ⟨z, w617143, w020316⟩ := w340419 γ (γ'.w883604 (mul_mem w623347 c2) hη (e2 ▸ w740360 γ'.two (mul_mem (mul_mem a3 hk) w331617))).1
  obtain ⟨e, -, rfl⟩ := w468405.1 hη
  have p1 := γ'.w202496 hd h w623347 w617143 (by
    rw [← mul_one (z * v * _), ← w355749, ← mul_assoc, mul_assoc _ _ u1, w915672, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 w020316, one_mul])
  obtain ⟨v', p2, w042049⟩ := w340419 γ p1
  have pi := w082909 (H := H) 1 δ
  have w694113 : H.w857491 1 δ * t' * (u * t * w456038) = v' * H.w857491 1 δ * w456038 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.w857491 1 δ * u1), ← mul_eq_one_comm.1 w042049, mul_assoc v', mul_assoc _ (H.w857491 (-1) δ),
      ← mul_assoc (H.w857491 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 w355749, mul_one]
  have q : ∀ {A B : w427199 n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.w857491 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := w138027 (w138027 (w740360 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.w857491 ν δ) fun s t => by
      rw [Matrix.smul_apply, w555103.w857491, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact w910959 hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (w740360 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (w821735 1 δ) w747348, fun i j => ?_⟩
  rw [w694113, inv_eq_right_inv (w962140 (w962140 (mul_eq_one_comm.1 w042049) pi) w709898), ← mul_assoc k']
  exact ⟨q 1 h1 (w828747 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) w331617 (w828747 p1) i j⟩

end w581521.w476069.v011509
