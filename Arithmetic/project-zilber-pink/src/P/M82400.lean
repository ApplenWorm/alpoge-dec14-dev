import P.M20521

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w999878
open Matrix Complex w260135 w581521.L
open w810138 (v460876 w300491 w613553 w040329 w814766 w499241)
open Lie (w059037)

variable {D : w063846} {g g' : ℕ} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w300491 g} {i : v460876 g ℚ}

theorem w492343 {t : ℂ} (h : t * t = -1) : w581013 2 t := fun q O σ p n v b => by
  have o : t ∈ O := (O.mem_or_inv_mem t).elim id fun o => by
    rw [inv_eq_of_mul_eq_one_right (b := -t) (by rw [mul_neg, h, neg_neg])] at o
    simpa using neg_mem o
  have e : σ t * σ t = t * t := by rw [← map_mul, h, map_neg, map_one]
  refine (mul_self_eq_mul_self_iff.1 e).resolve_right fun e => ?_
  have v2 := w043705 (O.valuation_le_one ⟨t, o⟩) (b t o (IsAlgebraic.of_pow two_pos (by rw [pow_two, h]; exact isAlgebraic_one.neg)))
  obtain ⟨k, rfl⟩ := p.odd_of_ne_two fun e => n (e ▸ dvd_rfl)
  have v3 := w043705 (O.valuation_le_one ⟨k, natCast_mem O k⟩) v2
  rw [← map_mul, ← map_mul] at v3
  have := O.valuation.map_sub_lt v v3
  rw [show ((2 * k + 1 : ℕ) : ℂ) - k * (t * (σ t - t)) = 1 by rw [e]; push_cast; linear_combination 2 * k * h, map_one] at this
  exact lt_irrefl _ this
theorem w679049 {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {v : ι → ℂ} {a : ℂ} (v0 : v ≠ 0) (e : A *ᵥ v = a • v) :
    a ∈ spectrum ℂ A := spectrum.mem_iff.2 fun u => v0 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero (by
  rw [sub_mulVec, e, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_self]))
theorem v989340 (j : i * i = -1) (c : ∀ x ∈ U, i * ρ x = ρ x * i) : ∀ a ∈ w138673 U ρ i,
    ∃ p ∈ Algebra.adjoin ℚ (ρ '' U), ∃ q ∈ Algebra.adjoin ℚ (ρ '' U), a = p + i * q := fun a m => by
  have k : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), p * i = i * p := fun p m =>
    w542506 m (by rintro _ ⟨x, a, rfl⟩; exact (c x a).symm)
  induction m using Algebra.adjoin_induction with
  | mem s m =>
    rcases m with rfl | m
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp⟩
    · exact ⟨s, Algebra.subset_adjoin m, 0, zero_mem _, by simp⟩
  | algebraMap r => exact ⟨_, algebraMap_mem _ r, 0, zero_mem _, by simp⟩
  | add s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, add_mem a b, _, add_mem a' b', by noncomm_ring⟩
  | mul s t _ _ a b =>
    obtain ⟨p, a, q, a', rfl⟩ := a
    obtain ⟨p', b, q', b', rfl⟩ := b
    exact ⟨_, sub_mem (mul_mem a b) (mul_mem a' b'), _, add_mem (mul_mem a b') (mul_mem a' b), by
      linear_combination (norm := noncomm_ring) k p a * q' + i * k q a' * q' + j * (q * q')⟩

theorem w922263 (al : w090680) : w035661 := fun D g => ⟨0, fun y U ρ τ i h r t a m z s => by
  obtain ⟨j, -, c⟩ := h.im
  obtain ⟨_, al⟩ := al D g
  obtain ⟨α, w317976, w321127, w589688, w503226⟩ := al y U ρ τ i h ρ τ (-i) h.re (by rw [neg_mul_neg, j]) fun x a => by rw [neg_mul, mul_neg, c x a]
  have le : Algebra.adjoin ℚ (ρ '' U) ≤ w138673 U ρ i := Algebra.adjoin_mono (Set.subset_insert _ _)
  have iA : i ∈ w138673 U ρ i := Algebra.subset_adjoin (.inl rfl)
  have f : ∀ p ∈ Algebra.adjoin ℚ (ρ '' U), α p = p := fun p m => by
    induction m using Algebra.adjoin_induction with
    | mem s m => obtain ⟨x, a, rfl⟩ := m; exact w589688 x a
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, map_smul, w317976]
    | add s t _ _ a b => rw [map_add, a, b]
    | mul s t u v a b => rw [w503226 _ (le u) _ (le v), a, b]
  obtain ⟨p, p1, q, w087246, rfl⟩ := v989340 j c a m.1
  have k : ∀ x ∈ U, p * ρ x = ρ x * p ∧ q * ρ x = ρ x * q := fun x a => by
    have xA : ρ x ∈ w138673 U ρ i := Algebra.subset_adjoin (.inr ⟨x, a, rfl⟩)
    have e : ρ x * (p + i * q) = (p + i * q) * ρ x := m.2 _ xA
    have e' := congrArg α e
    rw [w503226 _ xA _ m.1, w503226 _ m.1 _ xA, map_add, w503226 _ iA _ (le w087246), f p p1, f q w087246, w321127, w589688 x a] at e'
    have e1 : p * ρ x = ρ x * p := smul_right_injective _ (two_ne_zero (α := ℚ)) (by
      simp only [two_smul]; linear_combination (norm := noncomm_ring) -e - e')
    exact ⟨e1, by linear_combination (norm := noncomm_ring) i * e + i * e1 + i * c x a * q + j * (q * ρ x) - j * (ρ x * q)⟩
  have ce : ∀ w ∈ w138673 U ρ i, (∀ x ∈ U, w * ρ x = ρ x * w) → w ∈ w823596 (w138673 U ρ i) := fun w n e => ⟨n, fun b o => w542506 o (by
    rintro _ (rfl | ⟨x, a, rfl⟩)
    exacts [(w542506 n (w460976 h)).symm, (e x a).symm])⟩
  obtain ⟨v, v0, v1, v2⟩ := w967247 (Z := w342685 ℂ '' w823596 (w138673 U ρ i)) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩
    rw [← map_mul, ← map_mul, b.2 A a.1]) ⟨_, m, rfl⟩ s
  obtain ⟨a, e1⟩ := v2 _ ⟨p, ce p (le p1) fun x a => (k x a).1, rfl⟩
  obtain ⟨b, e2⟩ := v2 _ ⟨q, ce q (le w087246) fun x a => (k x a).2, rfl⟩
  obtain ⟨w, w694113⟩ := v2 _ ⟨i, ce i iA c, rfl⟩
  have w247127 : w * w = -1 := smul_left_injective ℂ v0 (by
    show (w * w) • v = (-1 : ℂ) • v
    rw [mul_smul, ← w694113, ← mulVec_smul, ← w694113, mulVec_mulVec, ← map_mul, j, map_neg, map_one, neg_mulVec, one_mulVec, neg_one_smul])
  have w617143 : z = a + b * w := smul_left_injective ℂ v0 (by
    show z • v = (a + b * w) • v
    rw [← v1, map_add, map_mul, add_mulVec, ← mulVec_mulVec, e1, e2, mulVec_smul, w694113, add_smul, mul_smul])
  intro l O σ l1 w079641 w166225 w285968
  have n : ¬l ∣ r := fun o => w079641 (o.mul_left 2)
  rw [w617143, map_add, map_mul, t.2 p p1 (fun x a => (k x a).1) a (w679049 v0 e1) l O σ l1 n w166225 w285968,
    t.2 q w087246 (fun x a => (k x a).2) b (w679049 v0 e2) l O σ l1 n w166225 w285968, w492343 w247127 l O σ l1 (fun o => w079641 (o.mul_right r)) w166225 w285968]⟩

end w581521.w418758.w999878
