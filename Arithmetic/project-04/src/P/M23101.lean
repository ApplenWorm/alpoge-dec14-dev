module
public import P.M41776

@[expose] public section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061 MvPolynomial

section Values
variable {K F : Type} [Field K] [Field F]

private lemma w557432 (z : v294081 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold v294081.val; simp [h]

private lemma v767216 (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]; exact map_zero z.φ

private lemma v511997 (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]; exact map_one z.φ

private lemma v422543 (z : v294081 K F) {y : K} (hy : y ≠ 0) (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) : z.val y ≠ 0 := by
  have key : z.φ ⟨y, h⟩ * z.φ ⟨y⁻¹, h'⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hy)
  rw [w557432 z h]; exact left_ne_zero_of_mul_eq_one key

end Values

private lemma w032826 (P : Pair) (u : Fin P.n → P.K) : w693344 P.w107538 u = P.w965591 u := by
  rw [w693344, Pair.w965591, ← Matrix.det_transpose]; rfl

private lemma v685085 (P : Pair) : (⊤ : IntermediateField ℚ P.K).FG := by
  classical
  exact ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.w501751]⟩

private lemma w152939 {F B ι : Type} [Field F] [NumberField F] [IsEmpty ι] (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) : w449595 (fun _ => (1 : F)) u a b = 0 := by
  simp [w449595]

private lemma w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))

private lemma w256609 (coordinate : w402889) (P : Pair) {F : Type} [Field F] [NumberField F]
    (z : v294081 P.K F) (i : Fin (P.M + 1)) : ht (z.val (P.x i)) ≤ v563462 P z := by
  have h0 : z.val (P.x 0) = 1 := by rw [P.x_zero, v511997]
  unfold ht v563462
  gcongr
  exact coordinate F P.M (fun i => z.val (P.x i)) h0 i

private abbrev w956067 (P : Pair) (𝒰 : v249888 P) (X : v386368) (ι : P.K →+* X.K) : Type :=
  {p : 𝒰.B × (Fin X.s → Fin P.n) // w693344 X.D (ι ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}

private lemma w562100 (𝒟 : Set ℕ) (gate : v477383 𝒟) (P : Pair) (𝒰 : v249888 P) (X : v386368)
    (ι : P.K →+* X.K) [Fintype (w956067 P 𝒰 X ι)] :
    ∃ w421579 Gg : Finset X.K, (∀ y ∈ w421579, y ∈ X.κ) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ c > (0 : ℝ),
      ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z : v294081 X.K F) (J : ℝ),
        0 < J → (∀ g ∈ Gg, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
        (∀ y ∈ w421579, ht (z.val y) ≤ ρ * J) → (∀ g ∈ Gg, ht (z.val g) ≤ C * J) → ∀ a b,
        δ * d * J ≤ w449595 (fun β : w956067 P 𝒰 X ι => z.val (w693344 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
          (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a b →
        ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
          eval (fun i => z.val (X.T i)) H = 0 := by
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · refine ⟨∅, ∅, by simp, fun δ hδ C => ⟨0, fun d _ c _ => ⟨1, one_pos, ?_⟩⟩⟩
    intro F _ _ hd z J w513829 _ _ _ _ a b hle
    have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    have h1 : (fun β : w956067 P 𝒰 X ι => z.val (w693344 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) = fun _ => 1 := by
      funext β; rw [w693344, Matrix.det_isEmpty, v511997]
    rw [h1, w152939] at hle
    have w372449 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
    exact absurd hle (not_le.mpr (mul_pos (mul_pos hδ w372449) w513829))
  · obtain ⟨w421579, Gg, w935674, -, -, hg⟩ := gate X hs (w956067 P 𝒰 X ι) (fun β => ι ∘ 𝒰.u β.1.1 ∘ β.1.2)
      (fun β i => (map_ne_zero ι).mpr (𝒰.ne_zero _ _)) (fun β => β.2)
    refine ⟨w421579, Gg, w935674, fun δ hδ C => ?_⟩
    obtain ⟨e, he⟩ := hg δ hδ C
    refine ⟨e, fun d hd c hc => ?_⟩
    obtain ⟨ρ, hρ, h⟩ := he d hd c hc
    exact ⟨ρ, hρ, fun F _ _ hF z J _ hG hD hS hC a b hle => h F hF z J hG hD hS hC a b hle⟩

theorem w607766 : w598364 := by
  intro w129731 coordinate compare contraction 𝒟 gate P 𝒰 ε hε γ _ X c ι T₀ hκ hT hgen
  classical
  obtain ⟨w400965, C0, w819175, w221876⟩ := w129731 P.K (Fin (P.M + 1)) P.x (Finset.univ.image 𝒰.gen)
    (fun f _ => by rw [P.w501751]; exact IntermediateField.mem_top)
  obtain ⟨ψ, Sc, Gc, N, w643354, -, -, hcon⟩ := contraction X P.K (v685085 P) ι P.n P.w107538 T₀ hT 𝒰.B 𝒰.u 𝒰.ne_zero
    (fun a => by rw [w032826]; exact 𝒰.w258796 a)
  obtain ⟨w421579, Gg, w935674, hg⟩ := w562100 𝒟 gate P 𝒰 X ι
  obtain ⟨w979360, C1, w821773, hR1⟩ := w129731 X.K γ c (Sc ∪ w421579) (fun f hf => by
    rw [← hκ]; rcases Finset.mem_union.1 hf with h | h
    exacts [w643354 f h, w935674 f h])
  obtain ⟨G2, w171972, w221389, w043364⟩ := w129731 X.K (γ ⊕ 𝒰.v185394) (Sum.elim c (ι ∘ 𝒰.gen)) Gg
    (fun f _ => by rw [hgen]; exact IntermediateField.mem_top)
  obtain ⟨w896646, w690464, w462811⟩ : ∃ w896646 : Finset P.K, (∀ β i, 𝒰.u β i ∈ w896646) ∧ ∀ β, P.w965591 (𝒰.u β) ∈ w896646 :=
    ⟨Finset.univ.image (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2) ∪ Finset.univ.image (fun β => P.w965591 (𝒰.u β)),
      fun β i => Finset.mem_union_left _ (Finset.mem_image_of_mem (fun q : 𝒰.B × Fin P.n => 𝒰.u q.1 q.2)
        (Finset.mem_univ (β, i))),
      fun β => Finset.mem_union_right _ (Finset.mem_image_of_mem (fun β => P.w965591 (𝒰.u β))
        (Finset.mem_univ β))⟩
  set w430765 : ℝ := (Fintype.card γ : ℝ)
  set A : ℝ := C1 * (1 + w430765)
  have hA : 0 ≤ A := mul_nonneg w821773 (by positivity)
  obtain ⟨e, he⟩ := hg (ε / 2) (by positivity)
    (w171972 * (1 + w430765 + Fintype.card 𝒰.v185394 * (C0 * (P.M + 2))))
  refine ⟨w400965 ∪ w896646 ∪ w896646.image (·⁻¹), Gc ∪ Gg ∪ w979360 ∪ G2, e, fun d hd η hη => ?_⟩
  obtain ⟨w334247, w566525, hgd⟩ := he d hd η hη
  have hA1 : 0 < A + 1 := by linarith
  have hN1 : 0 < (N : ℝ) + Sc.card * A + 1 := by positivity
  obtain ⟨ρ, w401770, w653026, w337119, w600184⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * (A + 1) ≤ w334247 ∧
      ρ * (N + Sc.card * A + 1) ≤ ε / 2 :=
    ⟨min 1 (min (w334247 / (A + 1)) ((ε / 2) / (N + Sc.card * A + 1))),
      lt_min one_pos (lt_min (div_pos w566525 hA1) (div_pos (by positivity) hN1)), min_le_left _ _,
      (le_div_iff₀ hA1).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀ hN1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ρ, w401770, ?_⟩
  intro F _ _ hF z₀ z hG₀ hG w119278 hcst w677666
  obtain ⟨hdisc, a, b, hab⟩ := w677666
  have w568790 : ∀ g ∈ Gc, g ∈ z.A := fun g h => hG g (by simp [h])
  have w048693 : ∀ g ∈ Gg, g ∈ z.A := fun g h => hG g (by simp [h])
  have w417284 : ∀ g ∈ w979360, g ∈ z.A := fun g h => hG g (by simp [h])
  have w688451 : ∀ g ∈ G2, g ∈ z.A := fun g h => hG g (by simp [h])
  have w736210 : ∀ g ∈ w400965, g ∈ z₀.A := fun g h => hG₀ g (by simp [h])
  have w107972 : ∀ y ∈ w896646, y ≠ 0 → z₀.val y ≠ 0 := fun y hy hy0 => v422543 z₀ hy0
    (hG₀ y (Finset.mem_union_left _ (Finset.mem_union_right _ hy)))
    (hG₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
  set s0 := v563462 P z₀ with w593243
  have w372449 : (0 : ℝ) < d := by rw [← hF]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w691115 : 1 ≤ ρ * s0 := le_trans (by linarith [w564298 F]) hdisc
  have w603819 : 0 < s0 := lt_of_not_ge fun h => by
    have := mul_nonpos_of_nonneg_of_nonpos w401770.le h; linarith
  have hs0 : 1 ≤ s0 := by have := mul_le_mul_of_nonneg_right w653026 w603819.le; linarith
  have w687996 : ∑ j, ht (z.val (c j)) ≤ w430765 * (ρ * s0) := by
    calc ∑ j, ht (z.val (c j)) ≤ ∑ _j : γ, ρ * s0 := Finset.sum_le_sum fun j _ => hcst j
      _ = w430765 * (ρ * s0) := by simp [w430765]
  have hS1 : ∀ f ∈ Sc ∪ w421579, ht (z.val f) ≤ A * (ρ * s0) := fun f hf =>
    calc ht (z.val f) ≤ C1 * (1 + ∑ j, ht (z.val (c j))) := hR1 F z w417284 f hf
      _ ≤ C1 * ((1 + w430765) * (ρ * s0)) := mul_le_mul_of_nonneg_left (by linarith) w821773
      _ = A * (ρ * s0) := by ring
  obtain ⟨a', b', hab'⟩ := compare F 𝒰.B (w956067 P 𝒰 X ι) (Fin P.n) (Fin X.s) Sc
    (fun β => z₀.val (P.w965591 (𝒰.u β))) (fun β i => z₀.val (𝒰.u β i))
    (fun β => z.val (w693344 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2))) (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i))))
    (fun k => z.val k) (z.val ψ) N (hcon F z w568790).1 (fun β => w107972 _ (w462811 β) (𝒰.w258796 β))
    (fun β i => w107972 _ (w690464 β i) (𝒰.ne_zero β i)) (fun w μ hμ hk β => by
      obtain ⟨e', w713276, h1, h3⟩ := (hcon F z w568790).2 w μ hμ (fun y hy => hk ⟨y, hy⟩) β
      have hj : z.val (ι (w693344 P.w107538 (𝒰.u β))) = z₀.val (P.w965591 (𝒰.u β)) := by
        rw [w032826]; exact w119278 (Sum.inr (Sum.inr β))
      refine ⟨⟨(β, e'), fun h0 => w713276 (by rw [h0, v767216])⟩,
        fun i' => ⟨e' i', w119278 (Sum.inr (Sum.inl (β, e' i')))⟩, ?_, ?_⟩
      · rw [← hj]; exact h1
      · intro hw; rw [← hj]; exact h3 hw) a b
  rw [hF] at hab'
  have hlh : logHeight (fun i => z₀.val (P.x i)) = d * s0 := by
    rw [w593243, v563462, hF]; field_simp
  rw [hlh] at hab
  have hK : (N : ℝ) + ∑ k : Sc, ht (z.val k) ≤ ε / 2 * s0 := by
    have e1 : ∑ k : Sc, ht (z.val k) ≤ Sc.card * (A * (ρ * s0)) := by
      calc ∑ k : Sc, ht (z.val k) ≤ ∑ _k : Sc, A * (ρ * s0) :=
            Finset.sum_le_sum fun k _ => hS1 k (Finset.mem_union_left _ k.2)
        _ = Sc.card * (A * (ρ * s0)) := by simp
    have e2 : (N : ℝ) ≤ N * (ρ * s0) := le_mul_of_one_le_right (Nat.cast_nonneg _) w691115
    have w694113 : ((N : ℝ) + Sc.card * A) * ρ ≤ ε / 2 := by linarith
    have w033666 : ((N : ℝ) + Sc.card * A) * (ρ * s0) ≤ ε / 2 * s0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w694113 w603819.le
    linarith
  have hfin : ε / 2 * d * s0 ≤ w449595 (fun β : w956067 P 𝒰 X ι => z.val (w693344 X.D (ι ∘ 𝒰.u β.1.1 ∘ β.1.2)))
      (fun β i => z.val (ι (𝒰.u β.1.1 (β.1.2 i)))) a' b' := by
    have := mul_le_mul_of_nonneg_left hK w372449.le
    linarith
  have w574023 : 0 ≤ ρ * A := mul_nonneg w401770.le hA
  have w779361 : ρ ≤ w334247 := by linarith
  have hD : 1 + Real.log |(discr F : ℝ)| ≤ w334247 * s0 :=
    hdisc.trans (mul_le_mul_of_nonneg_right w779361 w603819.le)
  have w391508 : ∀ y ∈ w421579, ht (z.val y) ≤ w334247 * s0 := fun y hy => by
    have := hS1 y (Finset.mem_union_right _ hy)
    have h2 : A * ρ ≤ w334247 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 w603819.le
    linarith
  have hx : ∑ k, ht (z₀.val (P.x k)) ≤ (P.M + 1) * s0 := by
    calc ∑ k, ht (z₀.val (P.x k)) ≤ ∑ _k : Fin (P.M + 1), s0 := Finset.sum_le_sum fun k _ => w256609 coordinate P z₀ k
      _ = (P.M + 1) * s0 := by simp
  have w728969 : ∀ i, ht (z₀.val (𝒰.gen i)) ≤ C0 * (P.M + 2) * s0 := fun i =>
    calc ht (z₀.val (𝒰.gen i)) ≤ C0 * (1 + ∑ k, ht (z₀.val (P.x k))) :=
          w221876 F z₀ w736210 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      _ ≤ C0 * ((P.M + 2) * s0) := mul_le_mul_of_nonneg_left (by linarith) w819175
      _ = C0 * (P.M + 2) * s0 := by ring
  have w376090 : ∀ g ∈ Gg, ht (z.val g) ≤ w171972 * (1 + w430765 + Fintype.card 𝒰.v185394 * (C0 * (P.M + 2))) * s0 :=
    fun g hg => by
      have h1 := w043364 F z w688451 g hg
      rw [Fintype.sum_sum_type] at h1
      have h2 : ∑ i : 𝒰.v185394, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))) ≤
          Fintype.card 𝒰.v185394 * (C0 * (P.M + 2) * s0) := by
        calc _ ≤ ∑ _i : 𝒰.v185394, C0 * (P.M + 2) * s0 := Finset.sum_le_sum fun i _ => by
              simp only [Sum.elim_inr, Function.comp_apply]; rw [w119278 i]; exact w728969 i
          _ = _ := by simp
      have h3 : ∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) ≤ w430765 * s0 := by
        simp only [Sum.elim_inl]
        have := mul_le_mul_of_nonneg_right w653026 w603819.le
        have w237132 : 0 ≤ w430765 := by positivity
        exact w687996.trans (mul_le_mul_of_nonneg_left (by linarith) w237132)
      calc ht (z.val g) ≤ w171972 * (1 + (∑ j : γ, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inl j))) +
            ∑ i : 𝒰.v185394, ht (z.val (Sum.elim c (ι ∘ 𝒰.gen) (Sum.inr i))))) := h1
        _ ≤ w171972 * ((1 + w430765 + Fintype.card 𝒰.v185394 * (C0 * (P.M + 2))) * s0) :=
            mul_le_mul_of_nonneg_left (by linarith) w221389
        _ = _ := by ring
  exact hgd F hF z s0 w603819 w048693 hD w391508 w376090 a' b' hfin

end w439130.V.v665907
