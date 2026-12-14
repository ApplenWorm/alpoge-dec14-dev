module

public import P.M45825
public import P.M09036
public import P.M95133
public import P.M46293
public import P.M91504
public import P.M45251
public import P.M20150
public import P.M62551
public import P.M74183
public import P.M81169

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687.w597828.w543356

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w175402 : ∀ w568087 k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (r : ℕ) (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → (∀ b, E.w328791 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.v886155 m r q → E.v886155 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      w530770 (E.S.v040221 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁))) (E.S.v040221 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
               (s / E.A).toNNReal • E.w837242 w683382 X w698149)) ≤ (E.Z ^ k)⁻¹ := by
  intro w568087 k
  obtain ⟨k', c₁, h₁⟩ := w541013.w922576 (L := L) (w568087 + 2) k
  obtain ⟨c₂, h₂⟩ := w566687.w072852 (L := L) w568087
  obtain ⟨c₃, h₃⟩ := w541013.w033484 (L := L) w568087
  obtain ⟨c₄, h₄⟩ := w597828.v022429 (L := L) w568087
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF r Θ s w408410 w918993 hS hS' hr hsA _ k₁
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w530396 : E.v364617 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have w211270 := w566687.v993887 E w683382 m q q' X w698149 w568087 hF
  obtain ⟨Ê, w443514, w125817⟩ := h₂ E w463963 w683382 m q q' X w698149 hF r hS' k₁
  obtain ⟨hm1, w677183, hU, hι, -, w285364, -, w665042, w901459, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast w677183.trans E.w941426
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ w857782) E.w654594.1.2.2.2.1
  have w671926 : (0 : ℝ) < (E.A : ℝ) := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) w019127.le)]
    exact mul_pos (by linarith) w019127
  have w287464 : E.w323743 m (Θ (w683382 k₁)) q := ⟨hm1, hmn, w677183, w408410 _, w665042⟩
  have w470435 : ∀ b, E.w323743 m (Θ b) q' := fun b => ⟨hm1, hmn, w677183, w408410 b, w901459⟩
  have w017821 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.w654594, E.w989337, w408410 b⟩
  have w353262 := h₄ E w486294 w683382 m q q' X w698149 hF Θ s w408410 hsA (Θ (w683382 k₁)) k₁ w287464
  have hUX : w369767 (fun o k => X k o) :=
    w063112.w812984 (E := fun o k => X k o) (E' := fun o b => w698149 b o) hU
  have w349065 : w369767 (fun o b => w698149 b o) :=
    w063112.w949131 (E := fun o k => X k o) (E' := fun o b => w698149 b o) hU
  have w123109 : w369767 (X k₁) := (w834876.mp hUX).1 k₁
  obtain ⟨w755456, w142204⟩ := (w834876 (E := fun b => w698149 b)).1 w349065
  have w767853 : w369767 (fun o k => E.w377375 w683382 X w698149 k o) :=
    w063112.w949131 (E := fun o b => w698149 b o) (E' := fun o k => E.w377375 w683382 X w698149 k o) w211270.1
  set V : w131897 → (κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D q') :=
    fun o => ((fun k' => E.w377375 w683382 X w698149 k' o), fun b => w698149 b.1 o) with w885043
  let w094317 : w778835 E.w.D q ≃ (Unit → w778835 E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have w513829 : w369767 (fun o (_ : Unit) => X k₁ o) := w063112.w523873 w123109 w094317
  let w457504 : w778835 E.w.D (E.P ^ r) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D q')) ≃
      (Unit → w778835 E.w.D (E.P ^ r)) × ((κ → w778835 E.w.D q) × ({b : ι // b ≠ w683382 k₁} → w778835 E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : w369767 (fun o => ((fun _ : Unit => Ê o), V o)) := w063112.w523873 w443514 w457504
  haveI := E.w.toExt.w175832
  obtain ⟨𝒦, hK, w275887, -⟩ := w525773 (W := E.w.W) w142204 (x := fun b => E.ℛ.w293067 (Θ b) q' (w698149 b))
    (fun b => ⟨E.ℛ.w252960 _ (w017821 b) w901459 (w755456 b), E.ℛ.fix _ (w017821 b) w901459 (w755456 b)⟩)
  have w428092 : (Finset.univ : Finset {b : ι // b ≠ w683382 k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ w683382 k₁ := by
    ext b; simp
  have hsub : w381257 (Finset.univ : Finset {b : ι // b ≠ w683382 k₁}) (fun i => E.ℛ.w293067 (Θ i.1) q' (w698149 i.1)) =
      w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) := by
    rw [← w428092, w368836.w200271 hK (Function.Embedding.subtype _) (fun i _ => w275887 _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → w778835 E.w.D q)) = E.w874025 κ q := by
    rw [w920300.w541013.w874025]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have w826553 : Real.log (Fintype.card (κ → w778835 E.w.D q)) ≤ E.Z ^ w568087 := hcard.trans_le w285364
  have w349016 : (Fintype.card {b : ι // b ≠ w683382 k₁} : ℝ) ≤ E.Z ^ w568087 :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have w038255 : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one w671926).2 hsA)
  have w543532 : E.v970510 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
      (s / E.A).toNNReal • E.w837242 w683382 X w698149) := by
    have h := h₃ E w530396 (ν := {b : ι // b ≠ w683382 k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => w698149 b.1) (fun _ => κ → w778835 E.w.D q) (fun _ o k => E.w377375 w683382 X w698149 k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) w349016
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ w081952)
      (fun b => w470435 b.1) (fun b => w755456 b.1) (fun _ => w767853) (fun _ => w826553) (fun _ => le_rfl) (fun _ => w038255)
    rw [← hsub]
    simpa [Finset.univ_unique, w541013.w837242] using h
  have w684799 : v050344 V (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
      (s / E.A).toNNReal • E.w837242 w683382 X w698149) := by
    have hb : v050344 V (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b))) :=
      (w140289 V).1.w381257 fun b hb => v050344.mono (E.ℛ.fix (w698149 b) (w017821 b) w901459 (w755456 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : v050344 V (E.w837242 w683382 X w698149) := v050344.mono (w866599 w767853.1) fun ω ω' h => congrArg Prod.fst h
    exact (w140289 V).1.box _ hb _ ((w140289 V).1.smul _ _ hA)
  have hres := h₁ E w371426 (ν := Unit) m r (fun _ => Θ (w683382 k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
      (s / E.A).toNNReal • E.w837242 w683382 X w698149)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ w081952) w677183 hr (fun _ => w287464)
    (fun _ => w918993 _) (fun _ => hS) w513829 hUV (fun _ => w125817) w543532 w353262.2.2.2.2.2 w684799
  have hsum : E.w158919 (fun _ : Unit => Θ (w683382 k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁) := by
    simp [w541013.w158919, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end w920300.w566687.w597828.w543356

end
