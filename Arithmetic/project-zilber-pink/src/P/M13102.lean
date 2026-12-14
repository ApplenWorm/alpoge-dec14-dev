import P.M04160

set_option autoImplicit false
noncomputable section
namespace w581521.H.U
open Matrix Complex w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 w521768 v132842)
open scoped IntermediateField
open NumberField

theorem w667821 {D : w063846} (C : D.v410370) {y} (h : y ∈ D.X) (O : ValuationSubring ℂ) :
    ∃ c₀, C.θ 3 y c₀ ≠ 0 ∧ ∀ c, v343061 (C.θ 3) c₀ y c ∈ O := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h)
  have : Nonempty (Fin (C.r 3)) := ⟨i⟩
  obtain ⟨c₀, hc⟩ := Finite.exists_max fun c => O.valuation (C.θ 3 y c)
  exact ⟨c₀, fun e => hi (by simpa [e] using hc i), fun c => by
    rw [← O.valuation_le_one_iff, v343061, map_div₀]; exact div_le_one_of_le₀ (hc c) zero_le⟩
theorem w067502 : w052258 := by
  intro w606828 fr w513829 hH D C ζ z m₀ w133764
  classical
  obtain ⟨a, a0, ho, fx, w397363⟩ := zeta z.1
  obtain ⟨c, cl⟩ := w633870 (m₀ := m₀) w606828 fr w513829 hH z w133764 (Fintype.equivFin _).toEmbedding ho
  generalize Fintype.card (w611616 (C.r 3) Empty) = m at cl
  have pa := w810138.w527224.w456837.w497977.v011996.mul (.const a)
  obtain ⟨d, hd⟩ := (((w810138.w527224.w456837.w497977.const (m * ((C.r 3 + 6) * (a + 1)) + 1)).mul (pa.pow 2)).add
    ((w810138.w527224.w456837.w497977.const (C.r 3)).mul ((w810138.w527224.w456837.w497977.const (2 ^ C.r 3)).mul (pa.mul (.const (C.r 3)))))).add (.const a)
  refine ⟨m, d + c, fun y k η U N P v 𝒬 w660186 hs w437290 hpr w260135 hk hQ => ?_⟩
  have := w660186.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  obtain ⟨k₁, _, le, w973183, r⟩ := w397363 k
  replace r := r.trans (Nat.mul_le_mul_right a hk)
  replace hd := (hd P w260135).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  refine (v426013.v458903 (W := w056596 C ζ m₀ m c B η y v) (· ∣ a) a.cast_nonneg (mul_nonneg (Nat.cast_nonneg _) le_rfl)
    (fun s h => w262382 a0 s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s _ h => v426013.w240502
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × (k₁ →+* ℂ) × Fin (C.r 3)) (fun i p => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        w413276 ζ (v343061 (C.θ 3) i.1 y) i.2.1 i.2.2.1 i.2.2.2 p) le_rfl (fun p b => ?_) fun i t ⟨p, b⟩ g => .v122109
      (cl y k k₁ η U N v _ _ _ _ t B w660186 hs le w973183 w437290 hpr (g p b).1 (g p b).2.1 ((Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left r 2)).trans (by omega)) ⟨p, b⟩ fun p b => (g p b).2.2)).mono
    (W' := w056596 C ζ m₀ m (d + c) B η y v) (fun s h => h.mono hs.1 le_rfl (Nat.le_add_left _ _)) ?_ ?_
  · obtain ⟨pp, O, vp, w757149, g⟩ := hQ p (h p b).1
    obtain ⟨σ, w711549, x, w890725, mv, gen⟩ := g rfl
    obtain ⟨c₀, n0, mem⟩ := w667821 C w660186.1 O
    have f := fx O σ (w867645 O vp pp (h p b).2) w711549
    obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, v343061 (C.θ 3) c₀ y c) = 1 := by
      by_contra! q
      exact w757149.1 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩ rfl
    have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
    obtain ⟨c₁, w382937⟩ := Finite.exists_max fun c => O.valuation (v343061 (C.θ 3) c₀ y c - σ (v343061 (C.θ 3) c₀ y c))
    refine ⟨(c₀, T, (σ : ℂ →+* ℂ).comp (algebraMap k₁ ℂ), c₁), n0, hT, pp, O, σ, vp, w711549, f, fun _ => rfl, fun e => mv ?_, un, mem, w382937⟩
    have q : ∀ c, σ (v343061 (C.θ 3) c₀ y c) = v343061 (C.θ 3) c₀ y c := fun c => by
      have := w382937 c
      rw [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    let F : w870640 := ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q
    refine (gen.2 (k ⊓ F) ⟨w660186.1, FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : k ⊓ F ≤ k)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : k ⊓ F ≤ k)), ⟨w660186.2.2.1, w057925 z f⟩, fun i j => ⟨w660186.2.2.2 i j, ?_⟩⟩ w890725).2
    rw [← div_div_div_cancel_right₀ n0]
    exact F.div_mem (q i) (q j)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, NumberField.Embeddings.card, mul_one]
    exact le_trans (by gcongr) (le_trans (by omega) hd : C.r 3 * (2 ^ C.r 3 * (P * a * C.r 3)) ≤ B)
  · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have := div_nonneg hs.1 P.cast_nonneg
    linarith

end w581521.H.U
