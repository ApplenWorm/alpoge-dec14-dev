module
public import P.M59972
public import P.M31066
public import P.M51902
public import P.M99591
public import P.M29101
public import P.M81766

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def w831230 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : w778835 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (w136914 b x), w847494 Ω x)

theorem w211928 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : w358406 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (w577662 : 𝔫 ≠ ⊥) (w761613 : 𝔫 ≤ Ideal.span {π}) {w283858 : ℝ}
    (w201026 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ w283858) (w631676 : 1 ≤ w283858) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (w035593 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (w976298 : 1 ≤ Ω)
    {q w962158 : ℕ} [NeZero q] [NeZero w962158] {X'' : w131897 → w778835 D q} {Y₀ : w131897 → w778835 D w962158} (hU : w369767 (v908891 X'' Y₀)) :
    let X : w131897 → w778835 D q := fun ω => X'' ω - w909024 b q (π * w136914 b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * w962158 / q + R * ((Ω : ℝ) + w283858) / w962158 + w283858 / Ω)
    ∃ (C : w131897 → ℕ) (Y' : w131897 → w778835 D w962158), w704569 C (v908891 X'' Y₀) ∧ Indep C X'' ∧ w704569 Y' (v908891 X Y₀) ∧
      w704569 Y₀ (v908891 X Y') ∧ w369767 (v908891 X Y') ∧
      ∃ (f : w778835 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 → w778835 D q × ℕ),
        v780494 (fun ω => f (X'' ω, C ω) ≠ (w831230 b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        v780494 (fun ω => g (w831230 b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have w193989 : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) w193989) hR
  have w190203 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have w798521 : 0 < w962158 := Nat.pos_of_ne_zero (NeZero.ne w962158)
  have w128787 : Indep X'' Y₀ := (w250976.1 hU).2.2
  have w775407 : w369767 X'' := (w250976.1 hU).1
  let e1 : w778835 D q × w778835 D w962158 ≃ w778835 D q × w778835 D w962158 :=
    { toFun := fun p => (p.1 - w909024 b q (π * w136914 b p.2), p.2)
      invFun := fun p => (p.1 + w909024 b q (π * w136914 b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have w815940 : w369767 (v908891 X Y₀) := hU.comp (w546029 e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * w283858 ≤ t ∧ (t : ℝ) < c * w283858 + 1 :=
    ⟨⌈c * w283858⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases w714837 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      w275264.w438355 hc1 (by linarith) w631676 ht' w976298 (by omega) w190203 w798521
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      w128787.symm.mono (fun _ _ _ => rfl) (w063112.w656511 X''),
      w063112.w240671 _ _, w063112.w240671 _ _, w815940, fun _ => 0, fun _ => 0,
      (w063112.w019106 _).trans h1, (w063112.w019106 _).trans h1⟩
  obtain ⟨rep, hrep, w514052⟩ := hb.v153612 w577662
  have w338965 : ∀ r, w154501 b (rep r) ≤ t := by
    intro r
    have h1 : (w154501 b (rep r) : ℝ) ≤ t :=
      (w514052 r).trans ((mul_le_mul_of_nonneg_left w201026 (by linarith)).trans ht)
    exact_mod_cast h1
  have w466107 : (Fintype.card (w778835 D w962158) : ℝ) = (w962158 : ℝ) ^ Fintype.card D := by
    simp [w778835, Fintype.card_fun, ZMod.card]
  have w504173 : ∀ x : w778835 D q, ∃ (H : w778835 D w962158 → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : w778835 D w962158 ≃ Fin (Fintype.card (w778835 D w962158)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (w275264.w957533 b π 𝔫 Ω w962158 t x (w275264.v049779 b π 𝔫 Ω x y) ∧
          J (H y) = w275264.v049779 b π 𝔫 Ω x y ∧ I (w275264.v049779 b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / w962158 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (w778835 D w962158) := by
    intro x
    have hg := w275264.w458823 hb hπ w577662 w761613 w201026 w631676 hR w035593 ht w714837 (w962158 := w962158) x
    dsimp only at hg
    obtain ⟨hs1, hsa, w423081, w373821⟩ := hg
    exact w387527 (w275264.v049779 b π 𝔫 Ω x) (w275264.w957533 b π 𝔫 Ω w962158 t x) hs1 hsa w423081
      (by rw [w466107]; exact w373821)
  choose H I J w528251 w626347 using w504173
  choose E hE using w528251
  let w694113 : w778835 D q × w778835 D w962158 ≃ w778835 D q × w778835 D w962158 :=
    { toFun := fun p => (p.1, p.2 + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : w778835 D q × w778835 D w962158 ≃ w778835 D q × Fin (Fintype.card (w778835 D w962158)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : w131897 → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : w131897 → w778835 D w962158 := fun ω => Y₀ ω + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π (X ω))
  have hW : v780494 (fun ω => w136914 b (X ω) ≠ w275264.w518412 b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * w962158⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * w136914 b (Y₀ ω))) :=
      w128787.mono (w063112.w656511 X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * w136914 b (Y₀ ω)) = -(π * w136914 b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, w154501 b (-(π * w136914 b (Y₀ ω))) ≤ ⌊c ^ 3 * R * w962158⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : w154501 b (-(π * w136914 b (Y₀ ω))) = w154501 b (π * w136914 b (Y₀ ω)) := by
        simp [w154501]
      rw [hneg]
      have h1 := hb.w387984 π (w136914 b (Y₀ ω))
      have h2 : (w154501 b (w136914 b (Y₀ ω)) : ℝ) ≤ w962158 := by exact_mod_cast (w861661 b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (w196986.w775159 ?_) (w155340 b w775407 hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = w251105 b (X'' ω) (-(π * w136914 b (Y₀ ω))) := by
      show X'' ω - w909024 b q (π * w136914 b (Y₀ ω)) = X'' ω + w909024 b q (-(π * w136914 b (Y₀ ω)))
      rw [← w011221, ← w011221, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [w275264.w518412, sub_eq_add_neg]
  have hF : v780494 (fun ω => ¬ (w275264.w957533 b π 𝔫 Ω w962158 t (X'' ω) (w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / w962158 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : w778835 D q × w778835 D w962158 → Prop := fun p =>
      ¬ (w275264.w957533 b π 𝔫 Ω w962158 t p.1 (w275264.v049779 b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = w275264.v049779 b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (w275264.v049779 b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := w063112.w134808 hU P
    refine (le_of_eq hpr).trans ?_
    unfold w932335.v780494
    have hp1 := Fintype.card_pos (α := w778835 D q)
    have hp2 := Fintype.card_pos (α := w778835 D w962158)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : w778835 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : w778835 D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : w778835 D q, (2 * c ^ 4 * R * (Ω + t + 1) / w962158 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (w778835 D w962158) :=
          Finset.sum_le_sum fun x _ => w626347 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w128625 : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => w577662 (Ideal.absNorm_eq_zero_iff.1 h))
  have w143720 : v780494 _ ≤ τ₀ := (w196986.w278166 _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact w275264.w266981 hc1 hdc hR1 w631676 w128625 ht ht' w714837 w190203 w798521))
  let f : w778835 D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 := fun p =>
    (w275264.w936599 (J p.1 p.2),
      w909024 b w962158 (w275264.w351540 π (w136914 b p.1 - w275264.v394629 b 𝔫 rep Ω (w275264.w936599 (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × w778835 D w962158 → w778835 D q × ℕ := fun p =>
    (w909024 b q (w275264.v394629 b 𝔫 rep Ω p.1 + π * w136914 b p.2),
      I (w909024 b q (w275264.v394629 b 𝔫 rep Ω p.1 + π * w136914 b p.2)) (w275264.w800434 p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (w196986.w775159 ?_) w143720,
    le_trans (w196986.w775159 ?_) w143720⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have w315701 : w369767 (v908891 X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (w546029 Φ)
    refine (w250976.1 w315701).2.2.symm.mono ?_ (w063112.w656511 X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + w909024 b w962158 (w275264.w963097 b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (w546029 e1)).comp (w546029 w694113)
  · intro ω w713276
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, w513829, hI⟩ := hc
    obtain ⟨m1, w066881, w894543, w258653⟩ := w275264.w130014 b hπ w761613 hrep w338965 w976298 (X'' ω) (Y₀ ω) hw
    apply w713276
    show (w275264.w936599 (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      w909024 b w962158 (w275264.w351540 π (w136914 b (X'' ω) -
        w275264.v394629 b 𝔫 rep Ω (w275264.w936599 (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (w831230 b 𝔫 Ω (X ω), Y' ω)
    rw [w513829]
    exact Prod.ext w066881 w894543.symm
  · intro ω w713276
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, w513829, hI⟩ := hc
    obtain ⟨m1, w066881, w894543, w258653⟩ := w275264.w130014 b hπ w761613 hrep w338965 w976298 (X'' ω) (Y₀ ω) hw
    apply w713276
    have hY' : Y' ω = w909024 b w962158 (w275264.w351540 π (w136914 b (X'' ω) -
        w275264.v394629 b 𝔫 rep Ω (w275264.w936599 (w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := w894543
    have hr : w831230 b 𝔫 Ω (X ω) = w275264.w936599 (w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω)) := w066881.symm
    have hx : w909024 b q (w275264.v394629 b 𝔫 rep Ω (w831230 b 𝔫 Ω (X ω)) + π * w136914 b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact w258653 hgd
    have hl : w275264.w800434 (w831230 b 𝔫 Ω (X ω)) = w275264.v049779 b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (w909024 b q (w275264.v394629 b 𝔫 rep Ω (w831230 b 𝔫 Ω (X ω)) + π * w136914 b (Y' ω)),
      I (w909024 b q (w275264.v394629 b 𝔫 rep Ω (w831230 b 𝔫 Ω (X ω)) + π * w136914 b (Y' ω)))
        (w275264.w800434 (w831230 b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end w883580.Field
