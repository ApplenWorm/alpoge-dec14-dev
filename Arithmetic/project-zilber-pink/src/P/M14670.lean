module

public import P.M07105

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def v647467 (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
abbrev w580425 (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (v647467 G₁ G q)

namespace w261637
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H)
    (c : ℕ) :
    ∃ c', ∀ (𝒜 : w892357) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (w501155 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (w364621 : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N w102026 : ℕ) (Ψ : ℝ), v162585 𝒜.P 𝒜.k 𝒜.f w501155 V →
    (∀ k o, w300739 𝒜.Γ c (ne k o)) → (∀ o p, w300739 𝒜.Γ c (be o · p)) →
    v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V (fun ω (a : X → Λ → 𝒜.W) => v777704 ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, w265480 (w372381 g) (be o ω) fun v s => a (ε (o, v)) (w364621 v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ w102026) →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ((∑ k, ∑ o, ne k o ω ^ 2 +
      ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : w580425 G₁ G → H → Equiv.Perm X') (w221757 : w580425 G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      w645653 𝒜 c' (card R) (N + 6 * w102026) (w855738 fun k => w313531 ε (pm k) (w221757 k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hc'⟩ := norm (Option (G₁ ⊕ G)) Unit (v647467 G₁ G)
    (by rintro (_ | _ | _) <;> simp [v647467, Fintype.card_pos]) c (δ := 1) one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε w501155 V ne ce be w364621 K N w102026 Ψ hV w713276 hbe h hK hK' hz hW hΨ =>
    ?_⟩
  have hf : Function.Injective fun k : D => port (k, false) :=
    fun _ _ e => congrArg Prod.fst (port.injective e)
  have e1 : ∀ {γ : Type} (s : D → γ) d k,
      Function.extend (fun k => port (k, false)) s d (port (k, false)) = s k := hf.extend_apply
  have cs : ∀ u, (∃ k, port (k, false) = u) ∨ ∀ {γ : Type} (s : D → γ) d,
      Function.extend (fun k => port (k, false)) s d u = d u :=
    fun u => (Classical.em _).imp id fun hu _ s d => Function.extend_apply' s d u hu
  have w894543 : ∀ {M : Type} [AddCommMonoid M] (φ : ℕ → M), φ 0 = 0 → ∀ s : D → ℕ,
      ∑ u, φ (Function.extend (fun k => port (k, false)) s 0 u) = ∑ k, φ (s k) := fun φ h0 s =>
    (Fintype.sum_of_injective _ hf _ _
      (fun u hu => by rw [Function.extend_apply' _ _ _ hu]; exact h0)
      fun k => by rw [e1]).symm
  let fl : Equiv.Perm H :=
    Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl D) (Equiv.swap false true)) port
  have hfl : ∀ k, fl (port (k, false)) = port (k, true) := fun k => by
    simp [fl, Equiv.Perm.viaEmbedding_apply]
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let w326395 : Option (G₁ ⊕ G) → Bool → X → X :=
    w855738 fun q => w313531 ε (q.elim pm fun _ => 1) (q.elim fl g)
  let μ : Option (G₁ ⊕ G) → X' × H → (R → F) → w488775 𝒜.z Λ := fun q p ω =>
    (q.elim (Function.extend (fun k => port (k, false)) (ne · p.1 ω) 0 p.2) (be p.1 ω ⟨p.2, ·⟩),
      (false, true), q.elim (Function.extend (fun k => port (k, false)) ce
        (fun u _ j => w364621 u ((u, .inl (Classical.arbitrary G₁)), j)) p.2)
        fun i b j => w364621 (w372381 g (p.2, i) b) ((p.2, i), j))
  have hs : ∀ q p ω, (μ q p ω).2.1 = (false, true) := fun _ _ _ => rfl
  have w557745 : ∀ {L : (R → F) → ℕ} C, w300739 𝒜.Γ c L →
      w300739 𝒜.Γ c fun ω => ((L ω, (false, true), C) : w488775 𝒜.z Λ) :=
    fun C h => h.map fun n => (n, (false, true), C)
  have hsum : ∀ {M : Type} [AddCommMonoid M] (φ : Option (G₁ ⊕ G) → ℕ → M), (∀ q, φ q 0 = 0) →
      ∀ ω, ∑ q, ∑ o, φ q (μ q (ε.symm o) ω).1 =
        ∑ k, ∑ x, φ none (ne k x ω) + ∑ x, ∑ p, φ (some p.2) (be x ω p) := fun φ h0 ω => by
    simp only [Fintype.sum_option, ← ε.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type, μ,
      Option.elim]
    congr 1
    · exact (sum_congr rfl fun x _ => w894543 _ (h0 _) _).trans sum_comm
    · exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸
    hc' 𝒜 X X R Λ w326395 (fun q _ o => μ q (ε.symm o)) K N w102026 (Ψ / (card G₁ * card G)) w501155 V hV
      (fun q v => w576120 _ q v) ?_ ?_ ?_ hz ?_ ?_⟩
  · rintro ⟨_ | i, -⟩ u
    · rcases cs u with ⟨k, rfl⟩ | hu
      exacts [.inr ⟨k, e1 _ _ _⟩, .inl (hu _ _)]
    · exact .inl rfl
  · intro q _ o
    refine w557745 _ ?_
    generalize ε.symm o = p; obtain ⟨x, u⟩ := p
    rcases q with _ | i
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [e1] using w713276 k x
      · simp only [Option.elim, hu]; exact w300739.const _
    · exact hbe x (u, i)
  · refine h.congr fun ω a => w279204 ⟨fun H => ⟨fun k x j => ?_, fun x ⟨v, i⟩ j => ?_⟩,
      fun H q o b j => ?_⟩
    · simpa [μ, e1, w326395, w855738, pm, hfl] using H none (ε (x, port (k, false))) () j
    · simpa [μ, w326395, w855738, w372381] using H (some i) (ε (x, v)) () j
    · obtain ⟨⟨x, u⟩, rfl⟩ := ε.surjective o
      rcases q with _ | i
      · rcases cs u with ⟨k, rfl⟩ | hu
        · simpa [μ, e1, w326395, w855738, pm, hfl] using H.1 k x j
        · simp [μ, hu]
      · simpa [μ, w326395, w855738, w372381] using H.2 x (u, i) j
  · intro q _ o ω
    generalize ε.symm o = p; obtain ⟨x, u⟩ := p
    rcases q with _ | i
    · rcases cs u with ⟨k, rfl⟩ | hu
      · simpa [μ, e1] using hK k x ω
      · simp [μ, hu]
    · exact hK' x ω (u, i)
  · intro ω hω
    simp only [Fintype.sum_unique]
    rw [hsum (fun _ n => n) fun _ => rfl]
    simpa only [Fintype.sum_prod_type] using hW ω hω
  · intro ω hω
    have h1 : (card G₁ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h2 : (card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.sum_unique, w488775.v204373, hs, Bool.false_eq_true, ↓reduceIte]
    rw [hsum (fun q n => (n : ℝ) ^ 2 / v647467 G₁ G q) fun q => by simp]
    refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (hΨ ω hω) (by positivity))
    simp only [v647467, Option.elim, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, sum_add_distrib, ← mul_sum, ← sum_div]
    push_cast
    field_simp

end w261637

end
end w357961.v810778.v900361
