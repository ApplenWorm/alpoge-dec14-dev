import P.M94713
set_option autoImplicit false

open MvPolynomial w675311 w341306

theorem w675311.w616211 : w675311.w519771 → w675311.w274341 → w675311.v129616 → w675311.w393837 := by
  intro hSB w297803 w415612 N n d a b K J _ _ _ I G hM w854536 hG
  obtain ⟨h1, h2, -, -, h5, w911673, -⟩ := hSB N K (w675311.gen G)
  obtain ⟨w167635, -, -, -⟩ := w297803 N K J G
  have hgen : w675311.gen G = Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d} := by
    show Ideal.span (Set.range G) = _
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun g hg => ?_)
    · rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩))
    · exact (Submodule.span_le (p := (Ideal.span (Set.range G)).restrictScalars K)).2
        (fun x hx => Ideal.subset_span hx) ((hG g).2 hg)
  have w577065 : w675311.v609327 (w675311.gen G) = I := by
    ext f
    rw [hM.cut f, ← hgen]
    exact Iff.rfl
  obtain ⟨P, hPp, w155366, w526189⟩ := hM.integral K (RingHom.id K)
  have w382133 : I.map (MvPolynomial.map (RingHom.id K)) = I := by
    rw [show (MvPolynomial.map (RingHom.id K) : w675311.v288669 N K →+* w675311.v288669 N K) = RingHom.id _ from
      RingHom.ext MvPolynomial.map_id, Ideal.map_id]
  have w737169 : w675311.v609327 I = I := by rw [← w577065]; exact h2
  have hIP : ∀ f ∈ I, f ∈ P := fun f hf => (w155366 f).2 (by rw [w382133]; exact fun _ => ⟨0, by simpa using hf⟩)
  have w903072 : ∀ f ∈ P, f ∈ I := fun f hf => by
    have h := (w155366 f).1 hf
    rw [w382133] at h
    rw [← w737169]
    exact h
  have w940141 : ∀ l, (X l : w675311.v288669 N K) ∉ P := fun l h =>
    MvPolynomial.X_ne_zero l (w526189 _ h (MvPolynomial.isHomogeneous_X (R := K) l))
  obtain ⟨e, γ, hc⟩ := hM.canonical
  have w344235 : w675311.w487496 n a b e (w675311.gen G) γ := (w911673 n a b e γ).1 (by rw [w577065]; exact hc)
  have hfr : ∀ (k : Type) [Field k] (φ : K →+* k) (x : Fin N → k), w675311.w662836 (w675311.gen G) φ x →
      ∃ w : Fin (n + 1) → Fin N → k, w675311.w012146 (w675311.gen G) φ x w := by
    intro k _ φ x hx
    obtain ⟨w, -, hw, hs, -⟩ := w344235.2 k φ x hx.1 hx.2
    exact ⟨w, hw, hs⟩
  have w387345 : w675311.w802996 (N - (n + 1)) G := by
    refine w415612 N (N - (n + 1)) K J G (fun k _ φ x hx => ?_) (fun ι κ => ?_)
    · obtain ⟨w, hw⟩ := hfr k φ x hx
      exact (((w167635 k φ x).2 hx).2 n w hw).2.1
    · intro l
      obtain ⟨f, hf⟩ := h5 (v015178 G ι κ) (fun k _ φ x hx => by
        obtain ⟨w, hw⟩ := hfr k φ x hx
        exact (((w167635 k φ x).2 hx).2 n w hw).2.2 ι κ) l
      have hfI : (X l * v015178 G ι κ) ^ f ∈ I := by rw [← w577065]; exact h1 hf
      have hm : v015178 G ι κ ∈ P :=
        (hPp.mem_or_mem (hPp.mem_of_pow_mem f (hIP _ hfI))).resolve_left (w940141 l)
      have w438260 : v015178 G ι κ ∈ w675311.v609327 (w675311.gen G) := by rw [w577065]; exact w903072 _ hm
      exact w438260 l
  have w217862 : w675311.w678714 (w675311.gen G) := by
    intro k _ _ φ l hl
    obtain ⟨Q, hQp, w068574, w347465⟩ := hM.integral k φ
    have w417636 : ∀ p ∈ I.map (MvPolynomial.map φ), p ∈ Q := fun p hp =>
      (w068574 p).2 fun _ => ⟨0, by simpa using hp⟩
    have w062432 : (∑ i, C (l i) * X i : w675311.v288669 N k) ∈ (I.map (MvPolynomial.map φ)).radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k), MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      by_cases h0 : x = 0
      · subst h0
        simp
      · have hon : w675311.w662836 (w675311.gen G) φ x := ⟨h0, fun f hf => by
          have hfI : f ∈ I := by rw [← w577065]; exact h1 hf
          have := MvPolynomial.mem_zeroLocus_iff.1 hx _ (Ideal.mem_map_of_mem (MvPolynomial.map φ) hfI)
          simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using this⟩
        have := hl x hon
        simpa [MvPolynomial.aeval_def, map_sum] using this
    obtain ⟨m, hm⟩ := w062432
    have w262360 : (∑ i, C (l i) * X i : w675311.v288669 N k) = 0 := w347465 _ (hQp.mem_of_pow_mem m (w417636 _ hm))
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (MvPolynomial.isHomogeneous_X (R := k) i).C_mul (l i))
    funext i
    have := congrArg (MvPolynomial.eval (Pi.single i (1 : k))) w262360
    simpa [Pi.single_apply] using this
  refine ⟨?_, w577065⟩
  unfold w675311.w022393 w675311.w128340
  refine ⟨⟨fun j => ((hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)).2, w387345, e, γ, w344235⟩, w217862,
    by rw [w577065]; exact w854536, fun f hf hd => (hG f).2 ⟨by rw [← w577065]; exact hf, hd⟩⟩
