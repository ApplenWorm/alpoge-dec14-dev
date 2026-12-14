import P.M35447
import P.M32220

noncomputable section

namespace w439130.w902588.w647378.w810215

open w439130.w902588

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem w120378 (hL : w325526) [w030724 k' F'] (hg : 2 ≤ w236986 k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : w877358 k' F', P.v494659 0 (b P.v901826)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : w030724 k' F').w059386
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.w348956 k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.w302471 k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra w713276
    have hmem : b x ∈ w169090 k' (-X.K) := by
      rw [hL.w335429 k' F']
      intro P
      have hz := P.w768506 hL.w477299
      obtain ⟨hDz, hK⟩ := X.w992032 hL.w041664 hL.w348956 hL.w302471 hL.w381394 P hz
      have w728137 : b x * D P.v901826 ≠ 0 := mul_ne_zero w713276 hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.w428718 w728137).mp hr
      rw [hL.w633397 k' F' P _ _ w713276 hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.v121985 (b x) + P.v121985 (X.D P.v901826) at h0
      omega
    have w795580 : (-X.K).v957260 < 0 := by
      rw [v211053.w354840, hL.w350606 k' F' X]
      omega
    rw [hL.w171880 k' F' _ w795580, Submodule.mem_bot] at hmem
    exact w713276 hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem w004236 : w076961 (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem w702620 (hL : w325526) (hE : w541819) [w030724 k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : w856400 i₁ j₁) (h₂ : w856400 i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ w236986 k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨w459568, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have w678924 := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := w459568
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' w225853
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, w225853] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := w678924 0 0 d' w004236 hd₂
  have w579418 : ∀ P : w877358 k F, P.v494659 0 ((0 : Derivation ℤ F F) P.v901826) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have w870564 := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' w004236 ha'
    (fun f => by rw [w225853, Derivation.zero_apply, map_zero])).1.mp w579418
  have w801027 := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ w004236 ha₂ hk₂).1.mp w579418
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : w877358 k' F', P.v494659 0 ((a' - a₂) P.v901826) := fun P => by
    rw [Derivation.sub_apply]
    exact P.w305260 hL.w633397 hL.w252861 (w870564 P) (w801027 P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (w120378 hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end w439130.w902588.w647378.w810215

namespace w439130.w902588.w647378

open w810215

theorem w241089 : w135624 := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    w702620 hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    w702620 hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end w439130.w902588.w647378
