import P.M74189
noncomputable section
namespace w439130.w618655
open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

namespace w404560

theorem w164370 {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Nat.pair a b ≤ Nat.pair a' b' := by
  refine le_trans (b := Nat.pair a' b) ?_ ?_
  · rcases ha.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_left b h).le
  · rcases hb.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Nat.pair_lt_pair_right a' h).le

theorem v685013 (w473844 : w634652) {r m n N N' : ℕ} {x : ℕ → ℂ} (h : N ≤ N') (hp : v010796 r x m n N) :
    v010796 r x m n N' := by
  obtain ⟨f, hf, hb⟩ := hp
  exact ⟨f, hf, fun i hi j hj l hl => (hb i hi j hj l hl).imp_right (w473844.mono h)⟩

theorem w488578 (w177507 : w799279) (w450218 : w766708) (w977862 : v304901) {E : List v107705} {r n N : ℕ}
    (H : ∀ (L : Subfield ℂ) (τ : ℂ), w902588.v696127 L τ → ∀ x, Proj E r x → w383403 r x →
      v858588 L τ (fun i : Fin r => x (2 * i + 1)) ≤ v858588 L τ fun i : Fin r => x (2 * i)) : ¬w731757 E r n N := by
  rintro ⟨γ, p, -, ⟨t0, w846707⟩, w264725⟩
  obtain ⟨τ, -, hτ⟩ := w177507.avoid ℕ γ ∅ Set.countable_empty
  have w713276 : p.val (v189870 τ γ) ≠ 0 := fun h0 => hτ ((w177507.relation γ τ).2 ⟨p, h0, t0, w846707⟩)
  obtain ⟨x, hpx, w246520, hnx⟩ := w264725 τ w713276
  obtain ⟨L, hB, hγ⟩ := w977862 γ τ hτ
  have e : (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) = γ := funext fun i => rfl
  have w719159 : v169189 r x n N (fun i => algebraMap L ℂ (⟨γ i, hγ i⟩ : L)) τ := by
    rw [e]
    exact hnx
  exact absurd (H L τ hB x hpx w246520) (not_le.2 (w450218 L ℂ τ hB r n N x _ w246520 w719159))

end w404560

open w404560 in
theorem w635045 : w158273 := by
  intro T w177507 SL C w350125 w473844 w450218 w977862 w510360 Ei
  let S : (List v107705 × ℕ × ℕ) × ℕ → (ℕ → ℂ) → Prop := fun q x => ¬Proj q.1.1 q.1.2.1 x ∨ ¬w383403 q.1.2.1 x ∨
    v010796 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 ∨
      w731757 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2
  have pE : Primrec fun q : (List v107705 × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have pr : Primrec fun q : (List v107705 × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pm : Primrec fun q : (List v107705 × ℕ × ℕ) × ℕ => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have w153357 : Primrec fun q : (List v107705 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have w069785 : Primrec fun q : (List v107705 × ℕ × ℕ) × ℕ => (Nat.unpair q.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have w573381 : Computable fun p : ((List v107705 × ℕ × ℕ) × ℕ) × ℕ => p.2 := Computable.snd
  have h1 : v750849 fun (q : (List v107705 × ℕ × ℕ) × ℕ) x => Proj q.1.1 q.1.2.1 x :=
    T.w773799.comp w510360.proj (v := fun p : ((List v107705 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List v107705 × ℕ × ℕ) × ℕ => (q.1.1, q.1.2.1)) (Primrec.pair pE pr).to_comp w573381
  have h2 : v750849 fun (q : (List v107705 × ℕ × ℕ) × ℕ) x => w383403 q.1.2.1 x :=
    T.w773799.comp w510360.w381627 (v := fun p : ((List v107705 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List v107705 × ℕ × ℕ) × ℕ => q.1.2.1) pr.to_comp w573381
  have h3 : v750849 fun (q : (List v107705 × ℕ × ℕ) × ℕ) x =>
      v010796 q.1.2.1 x q.1.2.2 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.w773799.comp w510360.pos (v := fun p : ((List v107705 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List v107705 × ℕ × ℕ) × ℕ =>
      (q.1.2.1, q.1.2.2, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pr (Primrec.pair pm (Primrec.pair w153357 w069785))).to_comp w573381
  have h4 : v750849 fun (q : (List v107705 × ℕ × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      w731757 q.1.1 q.1.2.1 (Nat.unpair q.2).1 (Nat.unpair q.2).2 :=
    T.w773799.comp w510360.w543017 (v := fun p : ((List v107705 × ℕ × ℕ) × ℕ) × ℕ => p.2) (f := fun q : (List v107705 × ℕ × ℕ) × ℕ =>
      (q.1.1, q.1.2.1, (Nat.unpair q.2).1, (Nat.unpair q.2).2))
      (Primrec.pair pE (Primrec.pair pr (Primrec.pair w153357 w069785))).to_comp w573381
  have hS : v750849 S :=
    T.w773799.or (C _ _ h1) (T.w773799.or (C _ _ h2) (T.w773799.or h3 h4))
  have w446516 : ∀ a x, ∃ c, S (a, c) x := by
    intro a x
    by_cases hp : Proj a.1 a.2.1 x
    · by_cases hl : w383403 a.2.1 x
      · obtain ⟨n, N, h⟩ := Ei a.1 a.2.1 a.2.2 x hp hl
        refine ⟨Nat.pair n N, Or.inr (Or.inr ?_)⟩
        simp only [Nat.unpair_pair]
        exact h
      · exact ⟨0, Or.inr (Or.inl hl)⟩
    · exact ⟨0, Or.inl hp⟩
  obtain ⟨w314287, w595136, w887166⟩ := w350125 (List v107705 × ℕ × ℕ) S hS w446516
  let w966260 : ℕ → ℕ := fun k => ((decode₂ (List v107705 × ℕ × ℕ) k).map w314287).getD 0
  have hN1 : Computable w966260 :=
    Computable.option_getD (Computable.option_map Primrec.decode₂.to_comp (w595136.comp Computable.snd).to₂)
      (Computable.const 0)
  let G : ℕ → ℕ := fun b => Nat.pair b (Nat.pair b b)
  have hG : Computable G :=
    (Primrec₂.natPair.comp Primrec.id (Primrec₂.natPair.comp Primrec.id Primrec.id)).to_comp
  let W : ℕ → ℕ := fun b => ∑ i ∈ Finset.range (G b + 1), w966260 i
  have hW : Computable W := (w465989 hN1).comp hG
  have hbound : ∀ (E : List v107705) (r m : ℕ), w314287 (E, r, m) ≤ W (encode E + r + m) := by
    intro E r m
    have hk : encode (E, r, m) ≤ G (encode E + r + m) := by
      simp only [Encodable.encode_prod_val, Encodable.encode_nat, G]
      exact w164370 (by omega) (w164370 (by omega) (by omega))
    have h1 : w966260 (encode (E, r, m)) = w314287 (E, r, m) := by
      show ((decode₂ (List v107705 × ℕ × ℕ) (encode (E, r, m))).map w314287).getD 0 = w314287 (E, r, m)
      rw [Encodable.encodek₂]
      rfl
    rw [← h1]
    exact Finset.single_le_sum (f := w966260) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  refine ⟨W, w733139.w366159 hW, fun E r m H x hp hl => ?_⟩
  obtain ⟨c, hc, hs⟩ := w887166 (E, r, m) x
  rcases hs with h | h | h | h
  · exact absurd hp h
  · exact absurd hl h
  · exact ⟨(Nat.unpair c).1, v685013 w473844 ((Nat.unpair_right_le c).trans (hc.trans (hbound E r m))) h⟩
  · exact absurd h (w488578 w177507 w450218 w977862 H)

end w439130.w618655
