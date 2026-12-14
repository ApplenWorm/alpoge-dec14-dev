module
public import P.M78228
public import P.M28587

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

private def w931885 (M : ℕ) : Finset ℂ := (Finset.range (8 * M ^ 2 + 1)).image (w794249 M ^ ·)

private theorem w546383 (M n : ℕ) : w794249 M ^ n ∈ w931885 M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Finset.mem_image.2 ⟨0, by simp, ?_⟩
    simp [w794249]
  · have hN : 8 * M ^ 2 ≠ 0 := by positivity
    have hζ : IsPrimitiveRoot (w794249 M) (8 * M ^ 2) := by
      have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
      rw [w794249]
      convert h using 3
      push_cast
      ring
    refine Finset.mem_image.2 ⟨n % (8 * M ^ 2), Finset.mem_range.2 ?_, ?_⟩
    · have := Nat.mod_lt n (Nat.pos_of_ne_zero hN)
      omega
    · conv_rhs => rw [← Nat.mod_add_div n (8 * M ^ 2), pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem w180138 {M : ℕ} (n : ℕ) {F : w034115 g} (hF : F ∈ w666587 g M) :
    w794249 M ^ n • F ∈ w666587 g M := by
  rw [Algebra.smul_def, map_pow]
  exact mul_mem (pow_mem (w536690 M) n) hF

private theorem w762244 {M : ℕ} {F : w034115 g} (T : Finset (w034115 g))
    (hT : ∀ G ∈ T, G ∈ w666587 g M)
    (h : ∀ Γ : w398124 g M, ∃ G ∈ T, ∃ n : ℕ, F = w794249 M ^ n • Γ.v576004 G) :
    ∃ S : Finset (w034115 g), (∀ G ∈ S, G ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ S, Γ.v576004 G = F := by
  classical
  refine ⟨(w931885 M ×ˢ T).image fun p => p.1 • p.2, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨c, H⟩, hp, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨hc, hH⟩ := Finset.mem_product.1 hp
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hc
    exact w180138 k (hT H hH)
  · obtain ⟨G, hG, n, rfl⟩ := h Γ
    refine ⟨w794249 M ^ n • G, Finset.mem_image.2 ⟨(w794249 M ^ n, G), ?_, rfl⟩, map_smul _ _ _⟩
    exact Finset.mem_product.2 ⟨w546383 M n, hG⟩

private theorem w593016 (c : w594081 g → ℂ) (F : w594081 g → w034115 g) :
    w637918 (fun s => c s • F s) = (∏ s, c s) • w637918 F := by
  have h : w999892.v882934 (fun s => c s • F s) =
      algebraMap ℂ (w034115 g) (∏ s, c s) * w999892.v882934 F := by
    unfold w999892.v882934
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold w637918
  rw [h]
  simp only [Algebra.smul_def]
  ring

private theorem w281821 {M : ℕ} {F G : w034115 g} (op : w034115 g → w034115 g → w034115 g)
    (w825371 : ∀ A B, A ∈ w666587 g M → B ∈ w666587 g M → op A B ∈ w666587 g M)
    (hΓ : ∀ (Γ : w398124 g M) A B, Γ.v576004 (op A B) = op (Γ.v576004 A) (Γ.v576004 B))
    (hF : ∃ S : Finset (w034115 g), (∀ G ∈ S, G ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ S, Γ.v576004 G = F)
    (hG : ∃ S : Finset (w034115 g), (∀ H ∈ S, H ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ H ∈ S, Γ.v576004 H = G) :
    ∃ S : Finset (w034115 g), (∀ H ∈ S, H ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ H ∈ S, Γ.v576004 H = op F G := by
  classical
  obtain ⟨w341306, w045178, hF⟩ := hF
  obtain ⟨w675311, w903318, hG⟩ := hG
  refine ⟨(w341306 ×ˢ w675311).image fun p => op p.1 p.2, fun H hH => ?_, fun Γ => ?_⟩
  · obtain ⟨⟨A, B⟩, hp, rfl⟩ := Finset.mem_image.1 hH
    obtain ⟨hA, hB⟩ := Finset.mem_product.1 hp
    exact w825371 A B (w045178 A hA) (w903318 B hB)
  · obtain ⟨A, hA, hAF⟩ := hF Γ
    obtain ⟨B, hB, w489823⟩ := hG Γ
    refine ⟨op A B, Finset.mem_image.2 ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, rfl⟩, ?_⟩
    rw [hΓ, hAF, w489823]
theorem w995457 {M : ℕ} {F : w034115 g} (hF : F ∈ w666587 g M) :
    ∃ S : Finset (w034115 g), (∀ G ∈ S, G ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ S, Γ.v576004 G = F := by
  classical
  refine w912193 (p := fun F => ∃ S : Finset (w034115 g), (∀ G ∈ S, G ∈ w666587 g M) ∧
      ∀ Γ : w398124 g M, ∃ G ∈ S, Γ.v576004 G = F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · refine ⟨{algebraMap ℂ (w034115 g) (w794249 M)}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _,
      Γ.v576004.commutes _⟩⟩
    rw [Finset.mem_singleton.1 hG]
    exact w536690 M
  · intro q
    refine ⟨{algebraMap ℚ (w034115 g) q}, fun G hG => ?_, fun Γ => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.1 hG]
      exact Subalgebra.algebraMap_mem _ q
    · exact RingHom.congr_fun (RingHom.ext_rat (Γ.v576004.toRingHom.comp (algebraMap ℚ (w034115 g)))
        (algebraMap ℚ (w034115 g))) q
  · intro c
    refine w762244 (Finset.univ.image (w252331 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hG
      exact w343485 M b
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm c)), _, Γ.w327721 c⟩
  · intro E
    refine w762244 (Finset.univ.image (w829896 M)) ?_ fun Γ => ?_
    · intro G hG
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hG
      exact w740119 M E'
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (Γ.perm ∘ E)), _, Γ.w297639 E⟩
  · intro F G hF hG w675870 w139292
    exact w281821 (· + ·) (fun _ _ => add_mem) (fun Γ => map_add Γ.v576004) w675870 w139292
  · intro F G hF hG w675870 w139292
    exact w281821 (· * ·) (fun _ _ => mul_mem) (fun Γ => map_mul Γ.v576004) w675870 w139292
  · intro F hF w675870 f i
    obtain ⟨w341306, w045178, w875129⟩ := w675870
    refine w762244 ((Finset.univ ×ˢ w341306).image fun p : Frame g M × w034115 g =>
      w637918 (Function.update (fun s => w252331 M (p.1 s)) i p.2)) ?_ fun Γ => ?_
    · intro H hH
      obtain ⟨⟨f', G⟩, hp, rfl⟩ := Finset.mem_image.1 hH
      exact w233715 (w045178 G (Finset.mem_product.1 hp).2) f' i
    · obtain ⟨G, hG, w927910⟩ := w875129 Γ
      refine ⟨_, Finset.mem_image.2 ⟨(Γ.perm ∘ f, G), Finset.mem_product.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩,
        ∑ s, Function.update (fun s => Γ.exponent (f s)) i 0 s + Γ.w118836, ?_⟩
      have w908846 : Function.update (fun s => w252331 M (f s)) i F = fun s =>
          w794249 M ^ Function.update (fun s => Γ.exponent (f s)) i 0 s •
            Γ.v576004 (Function.update (fun s => w252331 M ((Γ.perm ∘ f) s)) i G s) := by
        funext s
        by_cases hs : s = i
        · subst hs
          simp [w927910]
        · simp only [Function.update_of_ne hs, Function.comp_apply]
          exact Γ.w327721 (f s)
      rw [w908846, w593016, Γ.w531052, smul_smul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]

end w439130.w611278
