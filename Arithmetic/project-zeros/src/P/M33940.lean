module

public import P.M33881

@[expose] public section

namespace w920300.v850939

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466
open scoped NNReal

namespace w288274

theorem w097269 {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem w341835 (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  w097269 _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w234337 (w : w178017 L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : w816080}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.w464112 sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, w131897 → w778835 w.D ((fun _ => q) α)) :
    w.w551967 J X = w.w551967 (fun β => J (f β)) (fun β => X (f β)) := by
  unfold w178017.w551967 w381257
  rw [hf, List.map_map]
  rfl

end w288274

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def w986280 {ν β : Type} [Fintype ν] (η : ℝ) (w683382 : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => w683382 n = b), w697876 η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem w803454 (hl : w636186 L) (w₀ : w178017 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : w178017 L), w.tov166225 = w₀.tov166225 → ∀ (sc : w816080) (h : ℝ), w108486 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (w683382 : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => w683382 n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → w683382 n = w683382 n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.w464112 sc ((fun _ => q) n) fun τ' =>
        w189047.w321324 (w189047.w225257 (w556788 K (start n) (ψ n τ'))) h η,
      w089674 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, w417772 (w761053 L) K₀ (Real.log x) (w986280 L η w683382 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, w917169 (Real.log x) (w986280 L η w683382 start ψ b) +
          ∑ b, (w917169 (Real.log x) (w986280 L η w683382 start ψ b) *
              v296260 (Real.log x) (w986280 L η w683382 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * w917169 (Real.log x) (w986280 L η w683382 start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, w415243⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := w415243 a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ w683382 hν hβ w465220 start num ψ hψ hnum w807459
    hstart hdisj D J w513829
  obtain ⟨f, hf⟩ := w288274.w341835 ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      w738418 L η (fun α => eB (w683382 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        w986280 L η w683382 start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [w738418, w986280, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have w105017 : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (w738418 L η (fun α => eB (w683382 (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (w986280 L η w683382 start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (w683382 (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => w683382 n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact w465220 _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => w807459 _ τ j) (fun α => hstart _)
    (fun α α' w713276 hb τ h₁ h₂ => hdisj _ _ (fun e => w713276 (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : w369767 fun o (n : ν) => X (f.symm n) o :=
        w063112.w523873 hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → w131897 → w778835 w.D q) (f.symm_apply_apply α)
      have e := w288274.w234337 w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact w513829 _ hY)
  rw [w105017 (fun F => w417772 (w761053 L) K₀ (Real.log x) F), w105017 (fun F => w917169 (Real.log x) F),
    w105017 (fun F => w917169 (Real.log x) F * v296260 (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * w917169 (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end w920300.v850939
