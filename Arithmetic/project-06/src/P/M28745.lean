module
public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix
open Fintype (card)

private theorem w204145 (a k : ℕ) :
    a * w353121 a k ≤ w353121 a (k + 1) ∧ 2 * w353121 a k ≤ w353121 a (k + 1) := by
  unfold w353121
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem w920146 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : w439130.w966260.w930355.v721114 X b P) : w439130.w966260.w930355.v721114 X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem w594278 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.w131981 a X L k) (hL : L ≤ L') (hc : L' + w353121 a k' ≤ L + w353121 a k) :
    𝒢.w131981 a X L' k' := by
  obtain ⟨hs, w073567, hX, hH⟩ := h
  refine ⟨hs, w073567.trans hL, hX, fun H w004413 hHs => hH H w004413 (w920146 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem w037282 (hR : w311652) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (w262821 : 𝒢.w131981 a X L 4) (w573381 : 𝒢.v810589 X L v) {f : 𝒢.K}
    (hf : 𝒢.w799124 X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.w799124 X (L + ℓ.length * w353121 a 2) (w415962 v ℓ f)
  | [], _ => by simpa [w415962] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := w037282 hR w262821 w573381 hf ℓ (by omega)
    have hX : 1 ≤ X := by have := w262821.2.2.1; omega
    have h23 : a * w353121 a 2 ≤ w353121 a 3 ∧ 2 * w353121 a 2 ≤ w353121 a 3 := w204145 a 2
    have w341115 : a * w353121 a 3 ≤ w353121 a 4 ∧ 2 * w353121 a 3 ≤ w353121 a 4 := w204145 a 3
    have hmul : (ℓ.length + 1) * w353121 a 2 ≤ a * w353121 a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.w131981 a X (L + ℓ.length * w353121 a 2) 2 :=
      w594278 w262821 (by omega) (by omega)
    have w674706 : ∀ k, 𝒢.w799124 X (L + ℓ.length * w353121 a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (w573381.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * w353121 a 2)).2.2.2.2.2.1 _ (v i) hr ih w674706
    have e : L + (i :: ℓ).length * w353121 a 2 = L + ℓ.length * w353121 a 2 + w353121 a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem w640810 : w929608 := by
  intro hR w149453 𝒢 a X L j κ ν _ _ v Ψ w262821 hν hj w573381 hΨ
  have hX : 1 ≤ X := by have := w262821.2.2.1; omega
  have h23 : a * w353121 a 2 ≤ w353121 a 3 ∧ 2 * w353121 a 2 ≤ w353121 a 3 := w204145 a 2
  have w341115 : a * w353121 a 3 ≤ w353121 a 4 ∧ 2 * w353121 a 3 ≤ w353121 a 4 := w204145 a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.w799124 X (L + w353121 a 3) (w415962 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * w353121 a 2 ≤ a * w353121 a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (w037282 hR w262821 w573381 (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have w028323 : 𝒢.w131981 a X (L + w353121 a 3) 2 := w594278 w262821 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.w799124 X (L + w353121 a 3) (w415962 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ w415962 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => w415962 v s.1 (Ψ l)
  have w624315 : w221518 v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold w221518
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have w894793 : 𝒢.w796810 v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.w796810
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have w356269 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, w477261, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => w415962 v (e (q i)).1 (Ψ l)
    have w039302 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have w546605 : N.rank = card τ := by
      rw [← (w149453 ℚ 𝒢 a X _ w028323).1 _ _ N hν (fun i l => hS _ l), w039302.rank_matrix,
        Fintype.card_fin]
    have w426012 : M.rank = card τ := by
      rw [← (w149453 ℚ 𝒢 a X _ w028323).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, w356269, ← w477261, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = w221518 v Ψ j
    rw [w624315]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, w546605, w426012]
  · rw [w894793, ← w477261]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end w439130.V.w121505
