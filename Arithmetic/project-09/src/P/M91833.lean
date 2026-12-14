module
public import P.M34581
public import P.M09180

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 MvPolynomial Module

private theorem w784778 {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : w260337 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, w708344⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H w708344)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.w501751]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem w739660 (w637352 : w866641) (w855606 : w850248.w469660) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (w850248.v791290.w831726 t).2 ht
  obtain ⟨D, -, hD⟩ := w637352 K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [w850248.v791290.w268920, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine w855606 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem w267892 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.w965591 u = { P with w107538 := b }.w965591 u * (b.toMatrix P.w107538).det := by
  rw [Pair.w965591, Pair.w965591, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.w107538 j]
  rw [w850248.v791290.w268920, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem w518379 : w851057 := by
  intro w637352 w855606 G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := w739660 w637352 w855606 (w784778 hP)
  set c := (b.toMatrix P.w107538).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.w107538).ne_zero
  have w354342 : ∀ t i, w874488.w806722 P (𝒞.w667821 t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.w667821 t) ^ k) =
      ∑ a, w874488.w806722 P (𝒞.w667821 t) (𝒞.c t i a) *
        ∏ l, ({ P with w107538 := b } : Pair).w965591 (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [w267892 P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : w874488.v748001 { P with w107538 := b } m k fun i => f i / c ^ m := { 𝒞 with expand := w354342 }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with w107538 := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end w439130.V.w618655.w798481
