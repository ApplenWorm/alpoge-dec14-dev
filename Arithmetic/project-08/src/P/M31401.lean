module
public import P.M09629
public import P.M10604
public import P.M48789
public import P.M89703
public import P.M53655

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial IntermediateField Module w439130.w843312.w531718

private theorem w803823 {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (c : R[X]) {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b)
    (hc : c.natDegree ≤ b) :
    w291275 (M.charpoly.comp (C c * X)) (Fintype.card n * b) := by
  have he : M.charpoly.comp (C c * X) =
      ((compRingHom (C c * X)).mapMatrix (Matrix.charmatrix M)).det := by
    rw [← RingHom.map_det]
    rfl
  rw [he]
  refine w916354 _ fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_sub]
  have hC : compRingHom (C c * X) (C (M i j)) = C (M i j) := by simp
  rw [hC]
  refine w291275.v121055 ?_ ((w774642 _).mono (h i j))
  split_ifs
  · have hX : compRingHom (C c * X) X = C c * X := by simp
    rw [hX]
    simpa using ((w774642 c).mul w456748).mono         hc
  · simpa using w944149 (R := R) b

private theorem w663429 (hS : w394520) (hF : w389901) (g m : ℕ) (k K : Type)
    [Field k] [CharZero k] [Field K] [Algebra k K] (hK : w030724 k K) (hg : w236986 k K = g) (t y : K)
    (ht : Transcendental k t) (hm : finrank k⟮t⟯ K = m) (hy : v024771 k t y)
    (hadj : k⟮t, y⟯ = ⊤) :
    ∃ G : k[X][X], w887255 G t y ∧ w027929 G (m * (g + m * (2 * (g + 1)) + 2 * (g + 1))) ∧
      G.IsPrimitive := by
  classical
  obtain ⟨𝓑, rfl, w387345⟩ := hS k K hK t ht
  obtain ⟨-, w477261, -, hgen, -⟩ := hF k K 𝓑
  have hcard : Fintype.card 𝓑.v185394 = g := by rw [← hg, hgen w387345]
  have hmm : 𝓑.m + 1 = m := by rw [← hm, finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  subst hmm
  have hd : ∀ l, 𝓑.d l ≤ g + 1 := fun l => hcard ▸ w119525 𝓑 l
  have hj : ∀ a : 𝓑.v185394, (a.2 : ℕ) ≤ g := fun a => by
    have := a.2.isLt
    have := hd a.1
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (w477261 y hy)
  set Δ := w503575 𝓑 with w963605
  set M := w040556 𝓑 (w171812 𝓑 c) with w357003
  set G₀ := M.charpoly.comp (C Δ * X) with w149303
  have hΔ : Δ ≠ 0 := w682225 𝓑
  have hz : ∀ a, (aeval 𝓑.t Δ * y) * 𝓑.ω a = ∑ b, aeval 𝓑.t (M a b) * 𝓑.ω b := fun a => by
    rw [← hc, w903337, w882817]
  have hχ := w739136 (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom M _
    (fun a => 𝓑.ω a)
    (fun h => by simpa [𝓑.w692732] using congrFun h 0) hz
  have w432456 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y = 0 := by
    rw [w149303, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X]
    exact hχ
  have w627902 : G₀.natDegree = 𝓑.m + 1 := by
    rw [w149303, natDegree_comp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      natDegree_C_mul_X Δ hΔ,
      mul_one]
  have w026803 : G₀ ≠ 0 := fun h => by
    rw [h, natDegree_zero] at w627902
    omega
  have hcont : G₀.content ≠ 0 := fun h => w026803 (content_eq_zero_iff.1 h)
  have hsplit := eq_C_content_mul_primPart G₀
  refine ⟨G₀.primPart, ⟨ht, hadj, ?_, ?_, ?_⟩, ⟨?_, fun i => ?_⟩, isPrimitive_primPart _⟩
  · have h1 : G₀.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y =
        aeval 𝓑.t G₀.content * G₀.primPart.eval₂ (aeval 𝓑.t : k[X] →ₐ[k] K).toRingHom y := by
      conv_lhs => rw [hsplit]
      rw [eval₂_mul, eval₂_C]
      rfl
    rw [w432456] at h1
    have h2 : aeval 𝓑.t G₀.content ≠ 0 := fun h => hcont (transcendental_iff.1 ht _ h)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  · rw [natDegree_primPart, w627902]
    omega
  · rw [natDegree_primPart, w627902, hm]
  · rw [natDegree_primPart, w627902]
    exact Nat.le_mul_of_pos_right _ (by omega)
  · have w734129 : G₀.coeff i = G₀.content * G₀.primPart.coeff i := by
      conv_lhs => rw [hsplit]
      rw [coeff_C_mul]
    by_cases h0 : G₀.coeff i = 0
    · have : G₀.primPart.coeff i = 0 := by
        rw [h0] at w734129
        exact (mul_eq_zero.1 w734129.symm).resolve_left hcont
      simp [this]
    refine (natDegree_le_of_dvd ⟨G₀.content, by rw [w734129, mul_comm]⟩ h0).trans ?_
    have hM : ∀ a b, (M a b).natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) := fun a b =>
      w191382 𝓑 hd _ (w764444 𝓑 hd hj c) a b
    have w760243 : Δ.natDegree ≤ g + (𝓑.m + 1) * (2 * (g + 1)) + 2 * (g + 1) :=
      (w870818 𝓑 hd).trans ((Nat.le_add_left _ g).trans (Nat.le_add_right _ _))
    have hG := w803823 M Δ hM w760243 i
    rwa [Fintype.card_fin] at hG

private theorem w658499 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} {g : ℕ}
    (σ : Fin g → K) (e : ℕ) (h : ∀ a, v024771 k t (σ a)) :
    v024771 k t (∑ a : Fin g, σ a * (e : K) ^ a.val) := by
  unfold v024771
  rw [Finset.sum_smul]
  refine Submodule.sum_mem _ fun a _ => ?_
  have w239453 : (σ a * (e : K) ^ a.val) • KaehlerDifferential.D k K t =
      ((e : k) ^ a.val) • (σ a • KaehlerDifferential.D k K t) := by
    rw [← algebraMap_smul K ((e : k) ^ a.val), smul_smul, map_pow, map_natCast, mul_comm]
  rw [w239453]
  exact Submodule.smul_mem _ _ (h a)

private theorem w694040 {k : Type} [Field k] {G : k[X][X]} {n n' : ℕ} (h : w027929 G n)
    (hn : n ≤ n') : w027929 G n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem w177651 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    g * m ^ 2 ≤ w110500 g := by
  unfold w110500
  nlinarith [Nat.mul_le_mul hm hm, Nat.zero_le (g * m)]

private theorem w391012 {g m : ℕ} (hm : m + 1 ≤ 2 * g) :
    m * (g + m * (2 * (g + 1)) + 2 * (g + 1)) ≤ w110500 g := by
  unfold w110500
  nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm, Nat.zero_le (g * m),
    Nat.zero_le (m * m * g)]

theorem w128221 : w694077 := by
  intro hS hF k K _ _ _ _ hC t s ht hs hsr w141630 σ hσ w928440
  obtain ⟨𝓑, rfl, -⟩ := hS k K hC t ht
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hm := w439130.w843312.w110500 hS hF k K hC 𝓑.t s ht hs hsr w141630
  have htop := w439130.w843312.w635661 hS hF k K hC 𝓑.t s ht hs hsr w141630 σ hσ w928440
  obtain ⟨e, he, hy⟩ := w439130.w843312.w620123 k K 𝓑.t _ σ ht inferInstance htop
  obtain ⟨G, hG, w779249, w268925⟩ := w663429 hS hF _ _ k K hC rfl 𝓑.t _ ht rfl
    (w658499 σ e w928440) hy
  exact ⟨e, G, he.trans (w177651 hm), hG,
    w694040 w779249 (w391012 hm), w268925⟩

end w387988.w897473
