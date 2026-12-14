module
public import P.M77348
public import P.M41472

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def w557198 (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : v921748 k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem w516121 {t f : L} : f ∈ w557198 k t ↔ ∀ P : v921748 k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [w523590 k L]

theorem w984282 (t : L) (P : v921748 k L) : (w269440 k t)⁻ P = max (-P.v121985 t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, w042603]
  rfl

omit [IsAlgClosed k] [w523590 k L] in
private theorem w926864 {t : L} (P : v921748 k L) : P.v121985 t⁻¹ = -P.v121985 t := by
  rw [← zpow_neg_one, P.w674486]
  ring

private theorem w847143 (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem w370199 {D : w385141 k L} (hD : 2 * (w236986 k L : ℤ) ≤ D.degree) (S : Finset (v921748 k L)) :
    ∃ f ∈ w169090 D, f ≠ 0 ∧ ∀ P ∈ S, P.v121985 f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (v921748 k L))
  have w551031 (P : v921748 k L) : ¬w169090 D ≤ w169090 (D - v749107 P) := fun hle => by
    have e := w691504 (D := D) (by omega)
    have e' := w691504 (D := D - v749107 P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : v750528 D ≤ v750528 (D - v749107 P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := w251077 le_rfl (insert P₀ S) fun P _ => w551031 P
  refine ⟨f, hf, fun h => ?_, fun P hP => w345134 (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem w841454 {t : L} (ht : Transcendental k t) : 0 < (w269440 k t)⁻.degree := by
  have := w275895 ht
  rw [w674317 ht]
  exact_mod_cast Module.finrank_pos

theorem w354703 {t : L} {P : v921748 k L} : (w269440 k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [w984282, max_eq_right_iff, neg_nonpos, P.w866371]

theorem w411529 (t : L) : t ∈ w169090 (w269440 k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (w756711 t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (w269440 k t))]
  exact posPart_nonneg _

theorem w008773 {t f : L} :
    f ∈ w557198 k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ w169090 (m • (w269440 k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | w085608
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (w269440 k t)⁻.support, (-P.v121985 f).toNat, fun m hm => (w904456 w085608).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, w984282]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.w866371 f).2 (hf P hP)
      have h2 := (P.w866371 t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (w269440 k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, w354703]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : v921748 k L => (-P.v121985 f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.v121985 t < 0 := not_le.1 fun h => hP ((P.w866371 t).1 h)
      have h3 : ((-P.v121985 f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.v121985 f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := w459524.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, w354703.2 hP, smul_zero, WithZero.exp_zero] at this

theorem w877022 {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ w169090 (m • (w269440 k t)⁻) ↔ f ∈ w557198 k t ∧ f * t⁻¹ ^ m ∈ w557198 k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | w085608
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have w472461 (P : v921748 k L) : P.v121985 (f * t⁻¹ ^ m) = P.v121985 f - m * P.v121985 t := by
    rw [P.v232594 w085608 hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.w674486]
    ring
  simp only [w904456 w085608, w516121, ← v921748.w866371, w926864, w472461, Finsupp.smul_apply,
    nsmul_eq_mul, w984282, ← forall_and]
  exact forall_congr' fun P => w847143 m _ _

theorem w141631 {t : L} (ht : Transcendental k t) {Q : v921748 k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (v921748 k L), ∃ b ∈ w169090 (m • (w269440 k t)⁻), b ≠ 0 ∧ Q.v121985 b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.v121985 b = -(m • (w269440 k t)⁻) Q' := by
  classical
  refine ⟨2 * w236986 k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (w269440 k t)⁻.degree := w841454 ht
  have w307765 : (w269440 k t)⁻ Q = 0 := w354703.2 hQ
  have hm' : 2 * (w236986 k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, w085608, hS⟩ := w370199 (D := m • (w269440 k t)⁻ - v749107 Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, w916034 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, w085608, ?_,
    fun Q' hQ' w713276 => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, w307765, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne w713276,
      sub_zero]

end w439130.w250134
