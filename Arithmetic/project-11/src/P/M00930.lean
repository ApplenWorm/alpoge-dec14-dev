import P.M63410

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

namespace w940377

private theorem w276559 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w002467 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def w154686 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem w055500 (hB : w450958) (hIQ : w805625) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (F e : ℕ) (w809109 : κ → ℚ) (c' : γ' → ℚ) (x : ι → ℚ) (cS : κ ⊕ γ' → S) (q : Φ → ℚ)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (w213653 : q ∘ co = x)
    (hsym : ∀ f, v992012 e (num f) ∧ v992012 e (den f) ∧ w002467 (Sum.elim w809109 c') x (den f) ≠
        0 ∧
      w002467 (Sum.elim w809109 c') x (den f) * q (sym f) = w002467 (Sum.elim w809109 c') x (num
          f))
    (hunit : ∀ f, IsUnit (w002467 cS (v ∘ co) (den f)) ∧
      v (sym f) * w002467 cS (v ∘ co) (den f) = w002467 cS (v ∘ co) (num f))
    (w596255 : ∀ h, v992012 (2 * (F + 1) * (card Ψ * e + 1)) h → w002467 (Sum.elim w809109 c') x h =
        0 →
      w002467 cS (v ∘ co) h = 0) :
    w482214 F (Sum.elim w809109 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB F e ((κ ⊕ γ') ⊕ ι) Ψ ℚ S (Sum.elim (Sum.elim w809109 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← w276559, ← w276559]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← w276559, ← w276559, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← w276559] at h0 ⊢
      exact w596255 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim w809109 c') x) (q ∘ sym) ∘ w154686 =
      Sum.elim w809109 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun w213653 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ w154686 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : v992012 F (rename (w154686 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) F F h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem w029338 (hB : w450958) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : v963597 σ r} {𝒩 : w851305 σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ}
    {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ}
    {q : Φ → ℚ} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (w604799 : w195455 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (w213653 : q ∘ co = x)
    (w596255 : w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let F := w326601 (card σ + r) g W D l'
  have hF : 2 ≤ F := by simp only [F, w326601]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → v992012 a P →
      v992012 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), v992012 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg w636955.x w604799.names) l
  have w329053 : q (co l) = x l := congrFun w213653 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact w329053.trans hx.symm
    have := w596255 _ (mono _ 1 F (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := w604799.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : v992012 F P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : v992012 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have w081924 : v992012 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 F hF w081924
    have h0 : aeval (Sum.elim 𝓛.c (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans w329053.symm)
    have := w596255 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end w940377

open w940377 in
theorem w152639 : w940377 := by
  intro hB hIQ hE hC w436837 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 𝒩 𝓜 I c' w874362 x V A ν q num den
      co sym hM
    w213653 w604799 hsym S _ c T Θ v hI hP hT hunit w596255
  have w167572 := w055500 hB hIQ (w326601 (card σ + r) g W D l') e 𝓛.c c' x
      (c ∘ w874362) q v co sym num den
    w213653 hsym hunit w596255
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (w029338 hB w604799 w213653 w167572 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) T v w604799 w167572 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) v w604799 w167572 hu,
    w436837 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ w874362 ∘ Sum.inl) v w604799 w167572 hu⟩

end w403962.w820376.v477383
