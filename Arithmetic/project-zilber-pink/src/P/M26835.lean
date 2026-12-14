import P.M86903

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
variable {K : Type} [Field K]

theorem w404988 {α β : Type} [Nonempty α] [Fintype β] (f : α → β) (p : α → Prop) :
    ∃ s : Finset α, s.card ≤ Fintype.card β ∧ ∀ a, p a → ∃ b ∈ s, p b ∧ f b = f a := by
  classical
  exact ⟨univ.image (Function.invFunOn f {a | p a}), card_image_le, fun a h =>
    ⟨_, mem_image_of_mem _ (mem_univ (f a)), Function.invFunOn_pos ⟨a, h, rfl⟩⟩⟩
theorem v458770 {L : Type} [Field L] (φ : K →+* L) {x : K} {y : L} {n : ℕ} (a : x * x = n) (b : y * y = n) : φ x = y ∨ φ x = -y :=
  mul_self_eq_mul_self_iff.1 (by rw [← map_mul, a, b, map_natCast])
theorem w312980 [NumberField K] {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (x : P → K) (h : ∀ p, x p * x p = (p : ℕ)) :
    P.card ≤ 2 ^ finrank ℚ K := by
  classical
  obtain ⟨j⟩ : Nonempty (K →+* ℂ) := inferInstance
  have s := fun (φ : K →ₐ[ℚ] ℂ) p => v458770 φ.toRingHom (h p) (y := j (x p)) (by rw [← map_mul, h, map_natCast])
  rw [← Fintype.card_coe, ← AlgHom.card ℚ K ℂ, ← Fintype.card_prop, ← Fintype.card_fun]
  refine Fintype.card_le_of_injective (fun p φ => φ (x p) = j (x p)) fun p q e => by_contra fun n => ?_
  have t := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x p * x q)
  rw [sum_congr rfl (g := fun _ => j (x p * x q)) fun φ _ => by
      rw [map_mul, map_mul]
      by_cases c : φ (x p) = j (x p)
      · rw [c, (congrFun e φ).mp c]
      · rw [show φ (x p) = _ from (s φ p).resolve_left c, show φ (x q) = _ from (s φ q).resolve_left
          (mt (congrFun e φ).mpr c), neg_mul_neg],
    sum_const, card_univ, AlgHom.card, nsmul_eq_mul, mul_comm (_ : ℂ), ← div_eq_iff (Nat.cast_ne_zero.2 Module.finrank_pos.ne'),
    ← map_natCast (algebraMap ℚ ℂ), ← map_div₀] at t
  obtain ⟨r, c⟩ := (Rat.isSquare_natCast_iff (n := p * q)).1 ⟨_, (algebraMap ℚ ℂ).injective (by
    rw [map_mul, t, ← map_mul, mul_mul_mul_comm, h, h, ← Nat.cast_mul, map_natCast, map_natCast])⟩
  obtain rfl := Nat.isUnit_iff.1 ((Nat.squarefree_mul ((Nat.coprime_primes (hP _ p.2) (hP _ q.2)).2
    (Subtype.coe_ne_coe.2 n))).2 ⟨(hP _ p.2).squarefree, (hP _ q.2).squarefree⟩ r c.symm.dvd)
  exact (hP _ p.2).ne_one (Nat.eq_one_of_mul_eq_one_right c)
variable {l : ℕ} [hl : Fact l.Prime]
theorem w338237 (v : v921748 l) {σ : ℂ ≃+* ℂ} (h : v.v821721 σ) {r : ℂ} {n : ℕ} {y : ℤ} (e : r * r = n)
    (c : ‖((n - y * y : ℤ) : ℚ_[l])‖ < ‖((2 * y : ℤ) : ℚ_[l])‖ ^ 2) : σ r = r := (v458770 σ.toRingHom e e).resolve_right fun w => by
  have a : v.ν (y - r) = v.ν (r + y) := by
    rw [← v.iso σ h (r + y), map_add σ, map_intCast σ, show σ r = -r from w, neg_add_eq_sub]
  have b := v.w173738 (r + y) (y - r)
  rw [← v.nm, ← v.nm, map_intCast v.κ, map_intCast v.κ, show ((n - y * y : ℤ) : ℂ) = -((r + y) * (y - r)) by
    push_cast; linear_combination -e, v.ν.map_neg, map_mul, a, ← sq, show ((2 * y : ℤ) : ℂ) = r + y + (y - r) by
      push_cast; ring] at c
  rw [a, max_self] at b
  exact (pow_le_pow_left₀ (v.ν.nonneg _) b 2).not_gt c
theorem w305471 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : (p : ZMod 8) = q) (b : p = l ↔ q = l)
    (c : quadraticChar (ZMod l) p = 1 ↔ quadraticChar (ZMod l) q = 1) :
    ∃ y : ℤ, ‖(((p * q : ℕ) - y * y : ℤ) : ℚ_[l])‖ < ‖((2 * y : ℤ) : ℚ_[l])‖ ^ 2 := by
  by_cases e : p = l
  · refine ⟨p, ?_⟩
    rw [b.1 e, e, Nat.cast_mul, sub_self, Int.cast_zero, norm_zero]
    exact pow_pos (norm_pos_iff.2 (Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero (Int.natCast_ne_zero.2 hl.out.ne_zero)))) 2
  obtain rfl | o := eq_or_ne l 2
  · obtain ⟨k, rfl⟩ := hp.odd_of_ne_two e
    obtain ⟨m, w⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((((2 * k + 1) * q : ℕ) : ℤ) - 1 * 1) 8).1 (by
      push_cast at a ⊢
      rw [← a]
      generalize (k : ZMod 8) = x
      revert x
      decide)
    have t : ‖((2 : ℤ) : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
    refine ⟨1, ?_⟩
    rw [w, mul_one, Int.cast_mul, norm_mul, show ((8 : ℕ) : ℤ) = 2 ^ 3 from rfl, Int.cast_pow, norm_pow, t]
    linarith [Padic.norm_int_le_one (p := 2) m]
  have z : ∀ p : ℕ, p.Prime → p ≠ l → (p : ZMod l) ≠ 0 := fun p hp e w =>
    e ((Nat.prime_dvd_prime_iff_eq hl.out hp).1 ((ZMod.natCast_eq_zero_iff p l).1 w)).symm
  have p0 := z p hp e
  have q0 := z q hq (mt b.2 e)
  obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero p0 q0)).1 (by
    rw [map_mul]
    by_cases d : quadraticChar (ZMod l) p = 1
    · rw [d, c.1 d, mul_one]
    · rw [(quadraticChar_dichotomy p0).resolve_left d, (quadraticChar_dichotomy q0).resolve_left (mt c.2 d)]; rfl)
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  refine ⟨y, (Padic.norm_intCast_lt_one_iff.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (by
    push_cast; exact sub_eq_zero.2 hy))).trans_le (one_le_pow₀ (not_lt.1 fun w => ?_))⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (Padic.norm_intCast_lt_one_iff.1 w)
  rw [Int.cast_mul, Int.cast_ofNat] at this
  exact mul_ne_zero (z 2 Nat.prime_two o.symm) (left_ne_zero_of_mul (hy.symm.trans_ne (mul_ne_zero p0 q0))) this
theorem w246276 : w919769 := by
  classical
  refine ⟨Fintype.card (ZMod 8 × Prop × Prop → Prop), fun f => ?_⟩
  obtain ⟨P, p1, p2⟩ := Nat.infinite_setOf_prime.exists_subset_card_eq (2 ^ f)
  obtain ⟨r, r1, r2⟩ : ∃ r : P → ℂ, (∀ p, r p * r p = (p : ℕ)) ∧ ∀ p, starRingEnd ℂ (r p) = r p :=
    ⟨fun p => (√(p : ℕ) : ℝ), fun p => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast], fun _ => Complex.conj_ofReal _⟩
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range r) (Set.forall_mem_range.2 fun p =>
    IsIntegral.of_pow two_pos (by rw [sq, r1]; exact isIntegral_natCast _))
  have : NumberField (IntermediateField.adjoin ℚ (Set.range r)) := { to_finiteDimensional := fd }
  have m : ∀ p, r p ∈ IntermediateField.adjoin ℚ (Set.range r) := fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have ind : ∀ E : Subfield ℂ, (∀ p, r p ∈ E) → ∀ z ∈ IntermediateField.adjoin ℚ (Set.range r), z ∈ E := fun E h z c =>
    IntermediateField.adjoin_le_iff (T := E.toIntermediateField fun q => by
      rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ _).2 (Set.range_subset_iff.2 h) c
  have s := fun (σ : ℂ ≃+* ℂ) p => v458770 σ.toRingHom (r1 p) (r1 p)
  refine ⟨_, fd, (Nat.pow_le_pow_iff_right one_lt_two).1 (p2.symm.trans_le (w312980 (fun _ c => p1 c) (fun p => ⟨_, m p⟩)
    fun p => Subtype.ext (r1 p))), fun z c σ => ⟨ind ((IntermediateField.adjoin ℚ (Set.range r)).toSubfield.comap σ.toRingHom)
      (fun p => Subfield.mem_comap.2 ((s σ p).elim (fun e => e.symm ▸ m p) fun e => e.symm ▸ neg_mem (m p))) z c,
    ind ((starRingEnd ℂ).eqLocusField (RingHom.id ℂ)) r2 z c⟩, fun l _ v => ?_⟩
  let cl : P → ZMod 8 × Prop × Prop := fun p => ((p : ℕ), (p : ℕ) = l, quadraticChar (ZMod l) (p : ℕ) = 1)
  have k : ∀ σ, v.v821721 σ → ∀ p, σ (r p) = r p ↔ ∃ q, cl q = cl p ∧ σ (r q) = r q := fun σ h p =>
    ⟨fun c => ⟨p, rfl, c⟩, fun ⟨q, c, d⟩ => by
      obtain ⟨y, w⟩ := w305471 (l := l) (p1 q.2) (p1 p.2) (congrArg (·.1) c) (iff_of_eq (congrArg (·.2.1) c))
        (iff_of_eq (congrArg (·.2.2) c))
      have := w338237 v h (r := r q * r p) (by rw [mul_mul_mul_comm, r1, r1, Nat.cast_mul]) w
      rw [map_mul, d] at this
      exact mul_left_cancel₀ (left_ne_zero_of_mul ((r1 q).trans_ne (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero (p1 q.2))))) this⟩
  refine (w404988 (fun (σ : ℂ ≃+* ℂ) c => ∃ q, cl q = c ∧ σ (r q) = r q) v.v821721).imp fun _ e => ⟨e.1, fun σ h => (e.2 σ h).imp
    fun τ c => ⟨c.1, ind (σ.toRingHom.eqLocusField τ.toRingHom) fun p => ?_⟩⟩
  have := (k τ c.2.1 p).trans ((iff_of_eq (congrFun c.2.2 (cl p))).trans (k σ h p).symm)
  by_cases d : σ (r p) = r p
  · exact d.trans (this.2 d).symm
  · exact ((s σ p).resolve_left d).trans ((s τ p).resolve_left (mt this.1 d)).symm

end w581521.w608183.w119390
