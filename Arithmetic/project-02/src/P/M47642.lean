import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w382956 : w164825 := by
  intro hS hA hB hK hP hC w965514 L _ S G e ζ lam D β hβ h1 h2
  obtain ⟨-, hcu, -, w965006, w357076, -, -⟩ := hS L S
  obtain ⟨-, -, w456038, w475049, w303567, w824431, w353047, -⟩ := hK L S G e ζ lam D
  obtain ⟨-, p2, -, w182631⟩ := hP L S G e ζ lam D
  have hf : ∀ β ∈ S.w076362, S.w278090 (S.w278090 β) = β ∧ S.w278090 β ∈ S.w076362 ∧ S.w278090 β ≠ β := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (w357076 D.w093986 β hn).2 hβ
    ⟨(w965006 β hn h.1).2.2.1, h.2, (w965006 β hn h.1).2.1⟩
  have hπ := (w965514 L S G e ζ lam D β hβ).2.1 h2
  obtain ⟨i, P⟩ := β
  obtain ⟨hn, hd⟩ := mem_filter.1 hβ
  obtain ⟨φ, hφ⟩ := w824431 1 i (by rw [← (w456038 1 ⟨i, P⟩).1, pow_one, hπ])
  have hact : ∀ Q, G.π ⟨i, Q⟩ = ⟨i, v089970 φ Q⟩ := hφ.2.2
  have inj : ∀ {A B : w877358 L (S.K i)}, (⟨i, A⟩ : S.w931005) = ⟨i, B⟩ → A = B := fun h => by simpa using h
  have hr := (hC L S G e ζ lam D _ hβ).1 1 φ 1 hπ hφ h2
  rw [((hA L _ (S.X _)).1 _).2, mul_one, one_mul] at hr
  have hp := (w353047 1 i φ hφ).2.2 hd
  have ha := p2 i φ hφ hd
  have w890221 : ∀ Q, S.w426872 i Q = 1 → (⟨i, Q⟩ : S.w931005) ∈ S.w076362 := fun Q h =>
    mem_filter.2 ⟨by_contra fun h' => by simp [hcu, h'] at h, hd⟩
  have hmf : ∀ γ ∈ G.w043798, S.w278090 γ ∈ G.w043798 := fun γ h => by
    obtain ⟨a, b, c⟩ := mem_filter.1 h
    refine mem_filter.2 ⟨(hf γ a).2.1, fun h => b ?_, fun h => c ?_⟩ <;>
      rw [← (hf _ ((w475049 γ).2.2 a)).1, w303567 γ a, h, (hf γ a).1]
  have w263080 : ∀ s ⊆ G.w043798, (∀ γ ∈ s, S.w278090 γ ∉ s) → (s.card : ℝ) ≤ 4 * G.A e ζ := fun s hs h => by
    have h3 : (s.image S.w278090).card = s.card := card_image_of_injOn fun x hx y hy hxy => by
      rw [← (hf x (mem_filter.1 (hs hx)).1).1, hxy, (hf y (mem_filter.1 (hs hy)).1).1]
    have h4 : Disjoint s (s.image S.w278090) := disjoint_right.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact h y hy
    have h5 := card_le_card (union_subset hs (image_subset_iff.2 fun x hx => hmf x (hs hx)))
    rw [card_union_of_disjoint h4, h3] at h5
    have w911673 : (s.card : ℝ) + s.card ≤ G.w043798.card := by exact_mod_cast h5
    linarith
  have w528074 : ∀ Q, w443008 φ Q ≠ 1 → G.π ⟨i, Q⟩ ≠ ⟨i, Q⟩ := fun Q h h' =>
    h (Function.minimalPeriod_eq_one_iff_isFixedPt.2 (inj ((hact Q).symm.trans h')))
  rcases hB L _ _ _ φ e ζ _ _ hp (fun h => h1 (by rwa [h] at hφ)) P _ (by rw [hcu, if_pos hn])
    (inj ((hact P).symm.trans hπ)) hr with h | ⟨g1, d1, h⟩ | ⟨h, Q, w087246, w105579⟩ | ⟨h, hsq, Q, w087246, w105579⟩
  · exact .inl (by unfold w282760; linarith)
  · exact .inr (.inl ⟨g1, by change S.d i = 1; omega, by unfold w282760; linarith⟩)
  · have three : ∀ γ ∈ S.w076362, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ →
        γ ∈ G.w043798 ∧ S.w278090 γ ≠ γ ∧ S.w278090 γ ≠ G.π γ ∧ S.w278090 γ ≠ G.π (G.π γ) := fun γ a b c => by
      have h3 : ∀ γ ∈ S.w076362, G.π (G.π (G.π γ)) = γ → G.π γ ≠ γ → G.π γ ≠ S.w278090 γ := fun γ a b c h => by
        have : G.π (G.π γ) = γ := by rw [h, ← w303567 γ a, h, (hf γ a).1]
        exact c (by rwa [this] at b)
      refine ⟨mem_filter.2 ⟨a, c, h3 γ a b c⟩, (hf γ a).2.2, (h3 γ a b c).symm, fun h => ?_⟩
      refine h3 _ ((w475049 _).2.2 ((w475049 γ).2.2 a)) (by rw [b]) (fun h' => c (G.π.injective (G.π.injective h'))) ?_
      rw [b, ← h, (hf γ a).1]
    have a := w890221 Q w087246
    have c := w528074 Q (by omega)
    have b : G.π (G.π (G.π ⟨i, Q⟩)) = ⟨i, Q⟩ := by
      have := Function.isPeriodicPt_minimalPeriod (v089970 φ) Q
      rw [show Function.minimalPeriod (v089970 φ) Q = 3 from w105579] at this
      rw [hact, hact, hact]
      exact congrArg _ this
    generalize (⟨i, Q⟩ : S.w931005) = γ at a b c
    have a1 := (w475049 γ).2.2 a
    have c1 : G.π (G.π γ) ≠ G.π γ := fun h => c (G.π.injective h)
    have c2 : G.π (G.π (G.π γ)) ≠ G.π (G.π γ) := fun h => c1 (G.π.injective h)
    obtain ⟨m0, t0⟩ := three γ a b c
    obtain ⟨m1, t1⟩ := three _ a1 (by rw [b]) c1
    obtain ⟨w066881, t2⟩ := three _ ((w475049 _).2.2 a1) (by rw [b]) c2
    rw [b] at t1 t2 c2
    have := w263080 {γ, G.π γ, G.π (G.π γ)} (by simp [insert_subset_iff, m0, m1, w066881]) (by simp [t0, t1, t2])
    rw [card_eq_three.2 ⟨_, _, _, c.symm, c2, c1.symm, rfl⟩] at this
    exact .inl (by unfold w282760; push_cast at this h ⊢; linarith)
  · have a := w890221 Q w087246
    have c := w528074 Q (by omega)
    have hat := (w353047 1 i φ hφ).2.1 2
    rw [hsq] at hat
    by_cases hfl : G.π ⟨i, Q⟩ = S.w278090 ⟨i, Q⟩
    · refine .inr (.inr ⟨h, ⟨i, Q⟩, a, rfl, by rw [← hfl, hact], ?_⟩)
      have := (hC L S G e ζ lam D _ a).2 1 hfl hat
      rw [((hA L _ (S.X _)).1 _).2] at this
      rw [w282760, one_le_div (by exact_mod_cast D.pos)]
      exact_mod_cast Nat.le_of_dvd (Nat.add_pos_left (D.len _ (mem_filter.1 a).1).1 _)
        (D.prim.dvd_of_pow_eq_one _ this.symm)
    · have b : G.π (G.π ⟨i, Q⟩) = ⟨i, Q⟩ := by
        have := hat.2.2 Q
        rwa [((hA L _ (S.X _)).1 _).1] at this
      generalize (⟨i, Q⟩ : S.w931005) = γ at a b c hfl
      have a1 := (w475049 γ).2.2 a
      have t : S.w278090 (G.π γ) ≠ γ := fun h => hfl (by rw [← (hf _ a1).1, h])
      have m0 : γ ∈ G.w043798 := mem_filter.2 ⟨a, c, hfl⟩
      have m1 : G.π γ ∈ G.w043798 := mem_filter.2 ⟨a1, by rw [b]; exact c.symm, by rw [b]; exact t.symm⟩
      have := w263080 {γ, G.π γ} (by simp [insert_subset_iff, m0, m1])
        (by simp [t, (hf γ a).2.2, (hf _ a1).2.2, Ne.symm hfl])
      rw [card_pair c.symm] at this
      exact .inl (by unfold w282760; push_cast at this h ⊢; linarith)

end w439130.w902588.w526801
