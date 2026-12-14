import P.M64944
import P.M58570

set_option autoImplicit false
noncomputable section
namespace w399838.w476069
open Matrix w581521 w581521.L w581521.w476069
open w692049 (w555103)
open v011509 (w112899 v174850 w189449)
variable {N l R : ℕ} {H : w555103 N l}

theorem w205086 {K : Type} [Field K] {w : w189449 l} {g g' : w427199 N K} (s : w897359 H w g g') (δ : w112899 H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : w536022 H H r g' :=
  have m := s.mon.v308409 s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.v308409 s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.v345744 z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := v011509.w463425 i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.v345744 (by simp [p]) (e a) c u, mul_zero],
      s.w225675 _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem w799224 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : w189449 l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : w534253 R 6 ≤ c) : ∃ δ δ' : w427199 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : w427199 N k, w897359 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → w897359 H w (v081207 r δ) (v081207 r δ') := by
  choose r hr using d
  obtain ⟨D', δ', w747348, w583709, w462446⟩ := den σ s s h r
  have w141886 : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (w825663 H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (w825663 H.L ℤ).adjugate * (δ'ᵀ * w825663 H.L ℤ) := ⟨_, rfl⟩
  have a1 : w654880 R (2 * R ^ 5) D := hD ▸ ((w770866 h s.1 s.w825663).mul w747348).le h
  have a2 : ∀ a b, w654880 R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (w494552 s.1 (fun i j => by
    rw [adjugate_apply]
    refine w770866 (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [w590270 h, w639744, s.w825663 a b]) (w494552 (A := δ'ᵀ) s.1 (fun i j => w583709 j i) s.w825663) a b).le h
  replace w747348 : w654880 R (2 * R ^ 5) D' := w747348.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (w723330 σ s h ((w301140 h (by omega)).trans e) k u).2.1
  obtain ⟨w915672, w905775⟩ := w462446 k g' (w205086 q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← w947640]; exact mul_ne_zero γ.w825663.ne_zero w915672
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * w825663 H.L k = w825663 H.L k * g := by
      conv_lhs => rw [← q.hm.w825663 q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (w825663 H.L ℤ) = w825663 H.L k from
      Matrix.ext fun _ _ => by simp [w825663], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose w905775,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, w947640, mul_comm]
  have w506625 : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, w654880 R (4 * R ^ 5 + 8) x → w654880 R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (w841299 u o (((a.v121055 h b).w731930 h w506625).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, w654880 R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : w427199 N ℤ, ∃ y : A, y * D = 1 ∧ v081207 x (((c.factorial : ℤ) / D) • δ) = v081207 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.w731930 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [v081207, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, w223984, y2⟩ := i D a1 c1 δ
  obtain ⟨y', w501625, w822701⟩ := i D' w747348 w915672 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ w905775
  rw [y2, w822701]
  refine ⟨Matrix.ext fun a b => ?_, w033987 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((w494552 s.1 a2 w583709 a b).le h) (((a1.mul w747348).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [w590270 h, w639744])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [v081207, v081207, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, w223984, w501625, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (w494552 s.1 a2 (s.c j) a b)).le h) ((w494552 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => w137100 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [w689330] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [w689330]
    simp only [v081207, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, w223984, one_mul]
  · simp [v081207, z ((a2 a b).le h) w639744 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [v081207, z ((a2 a b).le h) (a1.le h) (by rw [en, q.w225675 a b j p f, mul_one])] using w223984
theorem w637160 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ w534253 R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    w753623 H A ∧ w112899 H A ∧ w141995 H A ∧ w369169 H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := w723330 σ s h (w301140 h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := w799224 σ s h (w467540 q.mon q.inv) _ (w301140 h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end w399838.w476069
