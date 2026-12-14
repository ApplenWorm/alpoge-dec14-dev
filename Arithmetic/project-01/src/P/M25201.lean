import P.M64389
set_option autoImplicit false

noncomputable section
namespace w810138.w527224.R
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w074208 w624951 w052118 v996760 w925139 v017302 w468274 w177209 w990159)
open w810138.w250134 (IC w455416 w377109 v436134 val w059768 v827334 w357067 w418758)
variable {g M m n : ℕ}

theorem w797208 (j : Bool) (v : w541248 (g + g)) : AnalyticAt ℂ (w701003 j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [w701003, w074208, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem w239501 (H : w777587) (w110828 : w193751) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → w541248 g} {c₀ : w529675 g M}
    (hβ : AnalyticOnNhd ℂ β v017302) (h : ∀ u ∈ v017302, sym (β u) ∈ w499241 g ∧ w814753 M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, v455516 M c₀ (sym (β u)) c ∈ w377109 (w617739 r y u)) {l : ℕ} (hl : 0 < l) (a : v574918 g) :
    w849500 r y fun u => v482476 l c₀ (sym (β u)) a := by
  refine w671177.2 ⟨fun u hu => ((w110828 g _ _ (h u hu).1).comp (hβ u hu)).div ((w110828 g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (w525053 hM h4 (by omega) (w113747 H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [w535501 hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (w250134.w058158 (w617739 r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem w267368 (H : w777587) (w110828 : w193751) : w630782 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ v017302, ∀ i, (β u).2 i ∈ w377109 (w617739 r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.w715738 _ (B.2 u hu)
    have a' : w617739 r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact w250134.w160371.2 fun O h h' => w250134.w160371.1 (w532761 φ (hξ i)) O (fun k => by simpa only [w892296] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => w701003 j (β u).1) v017302 := fun j u hu =>
    (w797208 j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => w671177.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨w239501 H w110828 hM h4 (h2 false) (fun u hu => ?_) hl a, w239501 H w110828 hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.w715738 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.w715738 _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : v574918 g → L}
theorem w671193 (H : w777587) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : w529675 g M} {τ : w300491 g} (hτ : τ ∈ w499241 g)
    (h1 : ∀ k, j (ζ k) = w977481 (2 * l) k) (h2 : ∀ a, j (U a) = v482476 l c₀ τ a) {x : w529675 g M → L}
    (h3 : ∀ c, j (x c) = v455516 M c₀ τ c) : w911996 (2 * (l : ℤ)) ζ U ∧
      ∀ (b : v574918 g) (c : w529675 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨w557246.w826934 j j.injective (by simp only [h1, h2]; exact w113747 H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, w535501 hM hl hc])⟩
theorem w642565 (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : w911996 (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : v574918 g) (c : w529675 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → w357067 T (U ((l : ℤ) • b)) D B) :
    (∀ k, w357067 T (ζ k) 0 1) ∧ ∀ a, w357067 T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := w525053 hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ w377109 T := fun a => w239502 (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : w377109 T →+* ℂ, w911996 (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [w250134.w273828 φ (a3 _), w250134.w273828 φ (w250134.w727165 (a1 _))]
    exact w557246.w779218 (w557246.w826934 (w377109 T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : w377109 T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (w557246.v064514 (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := w557246.v447657 (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := w283452 hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := w922529 (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, w250134.v939105 φ (natCast_mem _ _) (a3 a), w250134.v009364, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem w686649 {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : w911996 (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : w613553 g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), w557246.w348825 S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (w557246.w460357 S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.w443008]
  exact mul_mem (a2 _) (h2 b)
end
theorem w027630 (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := w994896.w943659 (by positivity) (w994896.w019502 hW (Nat.cast_nonneg l) (w994896.w962675 hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast w994896.w369498 hW (w994896.w571527 hW (w994896.w962675 hW (m + 1)) (w994896.w571527 hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast w994896.w369498 hW (w994896.w571527 hW (w994896.w962675 hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem w905690 (H : w777587) : w805687 := by
  intro g M m n w306891 hM
  obtain ⟨c, hc⟩ := w027630 g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G w463224 hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ w306891
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := w671193 H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := w671193 H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := w642565 hM h4 hl (w557246.w457717 s1 N) fun b c hc => by rw [s2 b c hc]; exact w463224.hs _
  obtain ⟨-, p'⟩ := w642565 hM h4 hl (w557246.w457717 t1 N) fun b c hc => by rw [t2 b c hc]; exact w463224.hs _
  obtain ⟨n1, w570428⟩ := hc X l hX
  have w074350 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two w570428
  let x : (Fin m ⊕ Unit) ⊕ ((w613553 g → Fin (4 * l)) ⊕ (w613553 g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (v436134 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (v436134 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a w463224.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨w747348, w583709⟩ := w686649 hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, w462446⟩ := w686649 hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ w463224.pos (hx (.inl (.inl i))), w747348 k, w583709 a, w462446 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (w463224.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) w074350
    · exact (p' _).mono (by omega) w074350

end w810138.w527224.R
