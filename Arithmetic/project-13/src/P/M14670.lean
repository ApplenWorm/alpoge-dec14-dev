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

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H) (c : ℕ) :
    ∃ c', ∀ (𝒜 : w892357) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (w501155 : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.w435135 → 𝒜.W) → w654877)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (w364621 : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N w102026 : ℕ) (Ψ : ℝ), v162585 𝒜.P 𝒜.k 𝒜.f w501155 V →
    (∀ k o, w300739 𝒜.Γ c (ne k o)) → (∀ o p, w300739 𝒜.Γ c (be o · p)) →
    v568754 𝒜 c N (w767388 𝒜.σ₁ w501155) V (fun ω (a : X → Λ → 𝒜.W) => v777704 ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, w265480 (w372381 g) (be o ω) fun v s => a (ε (o, v)) (w364621 v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ w102026) →
    (∀ ω, w767388 𝒜.σ₁ w501155 ω → ((∑ k, ∑ o, ne k o ω ^ 2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : w580425 G₁ G → H → Equiv.Perm X') (w221757 : w580425 G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      w645653 𝒜 c' (card R) (N + 6 * w102026) (w855738 fun k => w313531 ε (pm k) (w221757 k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (v647467 G₁ G)
    (by rintro (_ | _ | _) <;> simp [v647467, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε w501155 V ne ce be w364621 K N w102026 Ψ hR w802905 w538570 h w747348 w583709 hz hW hΨ => ?_⟩
  have hi : Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl : Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid : (D → ℕ) → H → w488775 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => w364621 u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1 : ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have w066881 : ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => w364621 u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have w894543 : ∀ s (φ : ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [w066881 s u hu, h]) fun k => by rw [m1]).symm
  have w258653 : ∀ s u, (mid s u).v204373 = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG : (0 : ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0 : ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (w855738 fun q : Option (G₁ ⊕ G) => w313531 ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => w364621 (w372381 g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N w102026 (Ψ / (card G₁ * card G))
    w501155 V hR (w576120 _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((w802905 k (ε.symm x).1).map fun s => ((s, (false, true), ce k) : w488775 _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (w300739.const _).congr fun ω => w066881 (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (w538570 (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => w364621 (w372381 g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)) : w488775 _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, w933934.w265480]
    refine w279204 (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, w855738, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, w855738, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [w066881 _ _ hu]
    · simp only [w855738, Bool.cond_true, Bool.cond_false, w213217, w372381, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using w747348 ..
      · simp [w066881 _ _ hu]
    · exact w583709 ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ : Finset D))]
      exact sum_congr rfl fun o _ => w894543 _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have w450000 := hΨ ω hω
    have w456038 : ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).v204373 : ℝ) ^ 2 = ∑ k, ∑ o, (ne k o ω : ℝ) ^ 2 := by
      rw [sum_comm (s := (univ : Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [w258653]
      exact_mod_cast w894543 _ (· ^ 2) rfl
    have w475049 : ∀ {T : Type} [Fintype T] (φ : X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ : Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at w450000
    simp only [sum_add_distrib, ← mul_sum] at w450000
    rw [w475049, w475049, ← w456038] at w450000
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, v647467, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [w488775.v204373, Bool.false_eq_true, ite_false] at w450000 ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G : ℝ) (card G₁), ← add_div]
    gcongr ?_ / _
    linarith

end w261637

end
end w357961.v810778.v900361
