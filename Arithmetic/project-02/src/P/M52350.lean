import P.M32288
import P.M06395

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

theorem w201854 (ρ : F →ₗ[Ω] Ω) {t : ℝ≥0} {A : Set F} (hA : ∀ a ∈ A, b (ρ a) ≤ t) {a : F} (h : a ∈ v248192 (v115716 b) A) :
    b (ρ a) ≤ t :=
  w936560 (fun a => b (ρ a) ≤ t) (by simp) hA (fun _ _ h h' => by simpa using b.map_add_le h h')
    (fun _ _ hc h => by simpa using (mul_le_of_le_one_left' hc).trans h) h

theorem w885941 (w222759 : w020313) {S : w753444 L} {M : w289150 Ω F S} {E : Finset S.w931005} {l : ℕ → S.w931005 → F →ₗ[Ω] Ω}
    {c : S.w931005 → Ω} {g : ℕ → S.w931005 → F} (h : w353527 X b M E l c g) (hb : v248192 (v115716 b) (v142819 X b 32) ⊆ v142819 X b 32)
    (hp : v347419 (v142819 X b 2) (v142819 X b 30) ⊆ v142819 X b 32) (c1 : ∀ β ∈ E, b (c β) < 1) {γ ν : ℕ}
    (G : ∀ w, Fin (dim γ w) → F) (q κ μ : Ω) (m : ℕ → ℕ) (ρ : Fin ν → F →ₗ[Ω] Ω) (e : Fin ν → Fin (dim γ 32))
    (hν : ν ≤ dim γ 2) (w456038 : b κ ≤ 1) (μ1 : b μ ≤ 1) (hm : ∀ i, 0 < m i) (hq : b q < b κ ^ (4 * dim γ 2 + 5) * b μ ^ 2)
    (sc : ∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ v142819 X b w) ∧
      ∀ f ∈ v142819 X b w, κ • f ∈ v248192 (v115716 b) (.range (G w)))
    (w575353 : ∀ i j, ρ i (G 32 j) = if j = e i then 1 else 0) (he : Function.Injective e)
    (r2 : ∀ i j j' k, b (κ * ρ i ((G 7 j * X.D (G 7 j') - G 7 j' * X.D (G 7 j)) * G 17 k)) ≤ b q ^ m i)
    (w080042 : ∀ i (j : Fin (dim γ 2)) k, ν ≤ j → b (κ * ρ i (G 2 j * G 30 k)) ≤ b q)
    (sp : ∀ f ∈ v142819 X b 32, (∀ β ∈ E, w360801 M β (f * M.gen X β ^ 32)) →
      μ ^ 2 • f ∈ v248192 (v115716 b) (v347419 (w374760 X b) (v142819 X b 17))) :
    ∃ σ : Fin ν → S.w931005, Function.Injective σ ∧
      (∀ i, σ i ∈ E ∧ b κ ^ (4 * dim γ 2 + 5) * b μ ^ 2 * b (c (σ i)) ≤ b q ^ m i) ∧
      ∀ β ∈ E, β ∉ Set.range σ → ∃ j : Fin (dim γ 2), ν ≤ j ∧ b κ ^ (2 * dim γ 2) ≤ b (l 2 β (κ • G 2 j)) := by
  have w374330 : ∀ {i j : ℕ}, i ≤ j → b κ ^ j ≤ b κ ^ i := pow_le_pow_right_of_le_one' w456038
  have p0 := pos_iff_ne_zero.mp (zero_le.trans_lt hq)
  have w450000 : 0 < b κ := pos_iff_ne_zero.mpr fun h => by simp [h] at p0
  have m0 : 0 < b μ := pos_iff_ne_zero.mpr fun h => by simp [h] at p0
  have w087246 : ∀ i, b q ^ m i ≤ b q := fun i => pow_le_of_le_one zero_le
    (hq.le.trans (mul_le_one' (pow_le_one' w456038 _) (pow_le_one' μ1 _))) (hm i).ne'
  have s2 := sc 2 (by simp)
  have w223391 := sc 32 (by simp)
  have g2 := fun β hβ => h.dual β hβ 2 le_rfl
  have w573140 := fun β hβ => h.dual β hβ 30 (by norm_num)
  have w884377 := fun β hβ => h.dual β hβ 32 (by norm_num)
  have w : ∀ f ∈ v142819 X b 32, (∀ β ∈ E, w360801 M β (f * M.gen X β ^ 32)) → ∀ i,
      b (κ ^ 4 * μ ^ 2 * ρ i f) ≤ b q ^ m i := fun f f1 f2 i => by
    have := w201854 (b := b) (κ ^ 4 • ρ i) (t := b q ^ m i) (by
      rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
      have := w201854 (κ • ρ i) (fun _ h => h) (w134866.w431925 X.D (G 7) (G 17) {φ | b ((κ • ρ i) φ) ≤ b q ^ m i}
        (r2 i) ((sc 7 (by simp)).2 x hx) ((sc 7 (by simp)).2 y hy) ((sc 17 (by simp)).2 z hz))
      convert this using 2
      simp only [Derivation.map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring) (sp f f1 f2)
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm (μ ^ 2), ← mul_assoc] using this
  obtain ⟨σ, σ1, σ2⟩ := w597665 w222759 b (fun i (β : E) => l 32 β (κ • G 32 (e i))) (fun β i => κ * ρ i (g 32 β))
    (κ ^ 2) (fun i β => h.le β β.2 _ _ (w223391.1 _))
    (fun β i => by
      simpa using w201854 (b := b) (ρ i) (t := 1) (by rintro _ ⟨j, rfl⟩; rw [w575353]; split_ifs <;> simp)
        (w223391.2 _ (w884377 β β.2).1))
    fun i i' => by
      obtain ⟨f1, f2⟩ := h.split (by norm_num) hb subset_rfl (fun β => l 32 β (κ • G 32 (e i)))
        (fun β hβ => h.le β hβ _ _ (w223391.1 _)) (w223391.1 (e i))
      have := ((w _ f1 (fun β hβ => f2 β hβ (by simp [hβ])) i').trans (w087246 _)).trans_lt
        (hq.trans_le (mul_le_mul_left (w374330 (show 5 ≤ _ by omega)) _))
      refine lt_of_mul_lt_mul_left (a := b κ ^ 3 * b μ ^ 2) ?_ zero_le
      convert this using 1
      · rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← b.map_neg, map_sub, map_sum, map_smul, w575353,
          ← Finset.sum_coe_sort E]
        simp only [map_smul (ρ i'), smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, he.eq_iff]
        congr 1
        split_ifs <;> ring
      · rw [map_pow]
        ring
  have hx : ∀ β : E, ∃ x : Fin (dim γ 2) → b.integer, ∑ j, x j • G 2 j = κ • g 2 β := fun β => by
    have := s2.2 _ (g2 β β.2).1
    rwa [w540369, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at this
  choose x hx using hx
  obtain ⟨τ, w565506, w381718⟩ := w597665 w222759 b (fun β j => x β j) (fun j (β : E) => l 2 β (κ • G 2 j)) (κ ^ 2)
    (fun β j => (x β j).2) (fun j β => h.le β β.2 _ _ (s2.1 _)) fun β β' => by
      have e1 : ∑ j, x β j * l 2 β' (G 2 j) = κ * l 2 β' (g 2 β) := by
        simpa [Subring.smul_def] using congrArg (l 2 β') (hx β)
      refine lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right (map_pow b κ 2 ▸ pow_pos w450000 2)
        (((g2 β β.2).2 β' β'.2).trans_lt (c1 _ β'.2)))
      simp only [map_smul, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, e1, ← map_mul, Subtype.coe_inj,
        eq_comm (a := β')]
      congr 1
      split_ifs <;> ring
  have a1 : ∀ i, b κ ^ (2 * dim γ 2) ≤ b (ρ i (g 32 (σ i))) := fun i => by
    have := σ2 i
    rw [map_pow, ← pow_mul, Fintype.card_fin, map_mul] at this
    exact (w374330 (by omega)).trans (this.trans (mul_le_of_le_one_left' w456038))
  have a2 : ∀ β : E, b κ ^ (2 * dim γ 2) ≤ b (l 2 β (κ • G 2 (τ β))) := fun β => by
    have := w381718 β
    rw [map_pow, ← pow_mul] at this
    exact (w374330 (Nat.mul_le_mul_left 2 (by simpa using Fintype.card_le_of_injective τ w565506))).trans this
  have a3 : ∀ i, τ (σ i) < ν := fun i => lt_of_not_ge fun hj => by
    have m1 := s2.1 (τ (σ i))
    obtain ⟨f1, f2⟩ := h.split (by norm_num) hb (P := {(σ i).1}) (by simp) (fun β => l 2 β (κ • G 2 (τ (σ i))))
      (by simpa only [Finset.mem_singleton, forall_eq] using h.le _ (σ i).2 _ _ m1) (hp ⟨_, m1, _, (w573140 _ (σ i).2).1, rfl⟩)
    have u1 := (w _ f1 (fun β hβ => f2 β hβ (by
      convert b.map_add_le (h.mul β hβ 2 30 _ m1 _ (w573140 _ (σ i).2).1) ((map_mul b _ _).trans_le
        ((mul_le_of_le_one_left' (h.le β hβ _ _ m1)).trans ((w573140 _ (σ i).2).2 β hβ))) using 2
      simp only [Finset.mem_singleton]
      split_ifs <;> ring)) i).trans (w087246 _)
    have w780697 := w201854 (κ • ρ i) (fun _ h => h) (w134866.v681293 (G 2 (τ (σ i))) (G 30) {φ | b ((κ • ρ i) φ) ≤ b q}
      (fun k => w080042 i _ k hj) ((sc 30 (by simp)).2 _ (w573140 _ (σ i).2).1))
    have w991243 := b.map_sub_le ((map_mul b (κ ^ 3 * μ ^ 2) _).trans_le ((mul_le_of_le_one_left'
      (w134866.v815630 (w134866.v049081 w456038 3) (w134866.v049081 μ1 2))).trans w780697)) u1
    have u4 : b κ ^ 4 * b μ ^ 2 * (b (l 2 (σ i) (κ • G 2 (τ (σ i)))) * b (ρ i (g 32 (σ i)))) ≤ b q := by
      convert w991243 using 1
      simp only [← map_pow, ← map_mul, Finset.sum_singleton, map_sub, map_smul (ρ i), smul_mul_assoc, mul_smul_comm,
        LinearMap.smul_apply, smul_eq_mul]
      congr 1
      ring
    refine hq.not_ge (le_trans ?_ ((mul_le_mul_right (mul_le_mul' (a2 _) (a1 i)) _).trans u4))
    exact (mul_le_mul_left (w374330 (show 4 * dim γ 2 + 4 ≤ _ by omega)) _).trans_eq (by ring)
  refine ⟨fun i => σ i, Subtype.val_injective.comp σ1, fun i => ⟨(σ i).2, ?_⟩, fun β hβ hn =>
    ⟨τ ⟨β, hβ⟩, ?_, a2 ⟨β, hβ⟩⟩⟩
  · have m1 := hb (w872667 (c1 _ (σ i).2).le (w173369 (w884377 _ (σ i).2).1))
    have u1 := w _ m1 (fun β hβ => by
      have := (h.iff β hβ _ _ m1 0 (by simp)).mpr (by
        rw [sub_zero, map_smul, smul_eq_mul, map_mul]
        by_cases e : β = σ i
        · exact e ▸ mul_le_of_le_one_right' (h.le _ hβ _ _ (w884377 _ hβ).1)
        · exact (mul_le_of_le_one_left' (c1 _ (σ i).2).le).trans (by simpa [e] using (w884377 _ (σ i).2).2 β hβ))
      simpa only [map_zero, sub_zero] using this) i
    simp only [map_smul, smul_eq_mul, map_mul, map_pow] at u1
    refine le_trans ?_ ((mul_le_mul_right (mul_le_mul_right (a1 i) _) _).trans u1)
    exact (mul_le_mul_left (mul_le_mul_left (w374330 (show 2 * dim γ 2 + 4 ≤ _ by omega)) _) _).trans_eq (by ring)
  · refine le_of_not_gt fun hj => hn ?_
    obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective (f := fun i => (⟨_, a3 i⟩ : Fin ν))).mp
      (fun i i' h => σ1 (w565506 (Fin.ext (Fin.mk.inj h)))) ⟨_, hj⟩
    exact ⟨i, congrArg Subtype.val (w565506 (Fin.ext (Fin.mk.inj hi)))⟩

end w439130.w893729.Loc
