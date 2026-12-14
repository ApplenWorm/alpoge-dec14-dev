module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open scoped NNReal ENNReal
open Module

private theorem w254391 {H : Type} [AddCommGroup H] [Finite H] {G K : AddSubgroup H} (h : G < K) :
    ∃ G₁, G ≤ G₁ ∧ G₁ ≤ K ∧ (G.relIndex G₁).Prime := by
  obtain ⟨G₁, c, le⟩ := exists_covBy_le_of_lt h
  refine ⟨G₁, c.le, le, ?_⟩
  have : IsSimpleAddGroup (G₁ ⧸ G.addSubgroupOf G₁) := by
    have : Nontrivial (G₁ ⧸ G.addSubgroupOf G₁) := QuotientAddGroup.nontrivial_iff.2 fun e =>
      c.lt.not_ge (AddSubgroup.addSubgroupOf_eq_top.1 e)
    refine ⟨fun N _ => ?_⟩
    have l₁ : G ≤ (N.comap (QuotientAddGroup.mk' _)).map G₁.subtype := fun a ha => ⟨⟨a, c.le ha⟩, by
      simp [(QuotientAddGroup.eq_zero_iff (N := G.addSubgroupOf G₁) ⟨a, c.le ha⟩).2 ha], rfl⟩
    refine (c.eq_or_eq l₁ (AddSubgroup.map_subtype_le _)).imp (fun e => eq_bot_iff.2 fun q hq => ?_)
      fun e => eq_top_iff.2 fun q _ => ?_
    · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact (QuotientAddGroup.eq_zero_iff a).2 (e.le ⟨a, hq, rfl⟩)
    · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨b, hb, e'⟩ := e.ge a.2
      exact (Subtype.ext e' : b = a) ▸ hb
  exact IsSimpleAddGroup.prime_card

variable {E F' F : Type} [Field E] [Field F'] [Field F] [Algebra w687479 E] [Algebra w687479 F'] [Algebra w687479 F]

public theorem w043134 (j : F →ₐ[w687479] E) (j' : F' →ₐ[w687479] E) (h : ∀ y, j' y ∈ Set.range j) :
    ∃ k : F' →ₐ[w687479] F, ∀ y, j (k y) = j' y :=
  ⟨((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[w687479] F).comp (j'.codRestrict j.range h), fun y =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (j'.codRestrict j.range h y))⟩

private theorem v193183 {l n : ℝ≥0} {a b a' b' : ℝ≥0∞} (hl : l ≠ 0) (hn : n ≠ 0) (pair : l * (b * a') ≤ a * b')
    (ih : n * b' ≤ b) (h₁ : l * b ≤ a) (h₂ : l * a' ≤ b') : (l * n : ℝ≥0) * a' ≤ a := by
  obtain rfl | h₀ := eq_or_ne b' 0
  · obtain rfl : a' = 0 := by simpa [hl] using h₂
    simp
  obtain rfl | ht := eq_or_ne b' ⊤
  · obtain rfl : b = ⊤ := by simpa [hn] using ih
    obtain rfl : a = ⊤ := by simpa [hl] using h₁
    exact le_top
  refine (ENNReal.mul_le_mul_iff_left h₀ ht).1 (le_trans (le_of_eq ?_)
    ((mul_le_mul_right (mul_le_mul_left ih a') l).trans pair))
  push_cast
  ring

public theorem w735492 : w644522 := by
  intro hN hS hP hA hF hC E H _ _ _ _ Θ law F' F _ _ _ _ _ _ G
  obtain ⟨ex, self, card, step⟩ := hA E H Θ
  obtain ⟨fix, deg⟩ := hF E H Θ
  induction G using WellFoundedGT.induction generalizing F' F with | ind G ih => ?_
  intro G' j j' s g φ x p f f' e
  obtain rfl | lt := p.1.eq_or_lt
  · obtain rfl : Θ.H₀ = G' := AddSubgroup.ext fun m => (self.2 m).trans (p.2 m).symm
    have b : Function.Bijective (IsScalarTower.toAlgHom w687479 F' F) := ⟨RingHom.injective _, fun y => by
      obtain ⟨z, hz⟩ := (f' (j y)).2 ((f (j y)).1 ⟨y, rfl⟩)
      exact ⟨z, j.injective ((e z).trans hz)⟩⟩
    rw [AddSubgroup.relIndex_self, Nat.cast_one, map_one, ENNReal.coe_one, one_mul]
    exact ((hN F' F s g φ x).2 (AlgEquiv.ofBijective _ b)).ge
  obtain ⟨G₁, l₀, l₁, hl⟩ := w254391 lt
  obtain ⟨w315772, p₁⟩ := ex G₁ l₁
  obtain ⟨l', idx, a, ha, b, hb, ζ, hζ, w085426⟩ := step G G₁ G' w315772 _ p p₁ l₀ hl rfl
  obtain ⟨E₁, f₁⟩ := fix G₁
  obtain ⟨E₂, f₂⟩ := fix w315772
  have l₂ : G₁ ≤ w315772 := l₁.trans (card _ _ p₁).1
  obtain ⟨k₀, e₀⟩ := w043134 E₂.val j' fun y =>
    (f₂ _).2 fun c hc => (f' _).1 ⟨y, rfl⟩ c (l' hc)
  obtain ⟨k₁, e₁⟩ := w043134 E₁.val E₂.val fun y =>
    (f₁ _).2 fun c hc => (f₂ _).1 ⟨y, rfl⟩ c (l₂ hc)
  obtain ⟨k₂, e₂⟩ := w043134 j E₁.val fun y =>
    (f _).2 fun c hc => (f₁ _).1 ⟨y, rfl⟩ c (l₀ hc)
  algebraize [(k₀ : F' →+* E₂), (k₁ : E₂ →+* E₁), (k₂ : E₁ →+* F)]
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := F') (A := E₂) fun c => (k₀.commutes c).symm
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := E₂) (A := E₁) fun c => (k₁.commutes c).symm
  have := IsScalarTower.of_algebraMap_eq (R := w687479) (S := E₁) (A := F) fun c => (k₂.commutes c).symm
  obtain ⟨-, d₁, t₁⟩ := deg E₁ F G G₁ j E₁.val l₀ f f₁ e₂
  obtain ⟨-, d₂, t₂⟩ := deg F' E₂ w315772 G' E₂.val j' l' f₂ f' e₀
  obtain ⟨σ₁, s₁⟩ := t₁ a ha
  obtain ⟨σ₂, s₂⟩ := t₂ b hb
  obtain ⟨Φ, _, _, i₁, i₂, σ, τ, y, pr, c₁, c₂, c₃, c₄, y₀, w067924⟩ := hC E H Θ law F E₂ j E₂.val G G₁ G' w315772 a b ζ
    (σ₁.restrictScalars w687479) (σ₂.restrictScalars w687479) p p₁ l₀ ha hb w085426 f f₂ s₁ s₂
  have ne : ζ • Θ.r b ≠ Θ.r b := fun q => hζ.ne_one hl.one_lt
    (smul_left_injective w687479 (Θ.w316633 b) (q.trans (one_smul _ _).symm))
  have n₁ : σ₁ ≠ 1 := fun q => by
    obtain ⟨z, hz⟩ := (f (Θ.r b)).2 ((p.2 b).1 hb)
    exact ne (by rw [← w085426, ← hz, ← s₁, q]; rfl)
  have n₂ : σ₂ ≠ 1 := fun q => by
    have : τ y = y := by
      have hy : y ∈ Subfield.closure _ := pr.2.2 ▸ Subfield.mem_top y
      refine RingHom.eqOn_field_closure (f := (τ : Φ →+* Φ)) (g := RingHom.id Φ) ?_ hy
      rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact (c₄ z).trans (by rw [q]; rfl)
      · exact c₃ z
    rw [this, eq_comm, mul_eq_right₀ (mul_ne_zero ((map_ne_zero σ).2 y₀) y₀), map_eq_one_iff _ (RingHom.injective _)]
      at w067924
    exact hζ.ne_one hl.one_lt w067924
  have up : ∀ y, k₂ (k₁ (k₀ y)) = algebraMap F' F y := fun y => j.injective (by
    change j _ = j _
    rw [e₂, e₁, e₀, e])
  have nz : ∀ {n : ℕ}, n ≠ 0 → s.v n ≠ 0 := fun h => (map_ne_zero s.v).2 (Nat.cast_ne_zero.2 h)
  rw [← AddSubgroup.relIndex_mul_relIndex G G₁ _ l₀ l₁, Nat.cast_mul, map_mul, ← up,
    show algebraMap F' F ∘ x = k₂ ∘ k₁ ∘ k₀ ∘ x from funext fun i => (up _).symm]
  exact v193183 (nz hl.ne_zero) (nz (AddSubgroup.index_ne_zero_of_finite))
    (hP E₁ F F' E₂ Φ i₁ i₂ s _ g (k₁ (k₀ φ)) (k₁ ∘ k₀ ∘ x) φ x σ₁ σ₂ σ τ y ζ hl d₁ (d₂.trans idx) pr c₁ c₂ c₃ c₄ y₀ hζ w067924)
    (ih G₁ (l₀.lt_of_ne fun q => hl.ne_one (by rw [q, AddSubgroup.relIndex_self])) E₂ E₁ w315772 E₁.val E₂.val s g (k₀ φ)
      (k₀ ∘ x) p₁ f₁ f₂ e₁) (hS E₁ F s _ g _ _ σ₁ hl d₁ n₁) (hS F' E₂ s _ g _ _ σ₂ hl (d₂.trans idx) n₂)

end w439130.w611278.Dual
