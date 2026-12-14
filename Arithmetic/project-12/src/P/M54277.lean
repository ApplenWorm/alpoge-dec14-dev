import P.M26318

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w635595 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hl zero_le' hn))
  · exact he
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hg zero_le' hn))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w839860 (a u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0) (i j : Fin 4) :
    v132842 D (fun k => u k * a (σ k)) i j = u i * u j * v132842 D a (σ i) (σ j) := by
  simp only [v132842, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem w427353 (w : Valuation F Γ) (a u : Fin 4 → F) (σ τ : Fin 4 → Fin 4) (hστ : ∀ i, σ (τ i) = i)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) :
    n746359 w (fun k => u k * a (σ k)) = n746359 w a ∧ f670928 D w (fun k => u k * a (σ k)) = f670928 D w a := by
  have w573381 : ∀ k, w (u k * a (σ k)) = w (a (σ k)) := fun k => by rw [map_mul, hw, one_mul]
  have hn : n746359 w (fun k => u k * a (σ k)) = n746359 w a := by
    apply le_antisymm
    · show (Finset.univ.sup fun i => w (u i * a (σ i))) ≤ _
      apply Finset.sup_le; intro i _; simp only [w573381]; exact w397330 w a _
    · show (Finset.univ.sup fun i => w (a i)) ≤ _
      apply Finset.sup_le; intro i _
      have := w397330 w (fun k => u k * a (σ k)) (τ i)
      simp only [w573381] at this
      rw [hστ] at this
      exact this
  refine ⟨hn, ?_⟩
  unfold f670928; rw [hn]; congr 1
  have hp : ∀ i j, w (v132842 D (fun k => u k * a (σ k)) i j) = w (v132842 D a (σ i) (σ j)) := fun i j => by
    rw [w839860 a u σ hu, map_mul, map_mul, hw, hw, one_mul, one_mul]
  apply le_antisymm
  · apply Finset.sup_le; intro q _; simp only [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le; intro q _
    show w (v132842 D a q.1 q.2) ≤ _
    calc w (v132842 D a q.1 q.2) = w (v132842 D (fun k => u k * a (σ k)) (τ q.1) (τ q.2)) := by rw [hp, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (fun k => u k * a (σ    k)) q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2))

theorem w369557 {a : Fin 4 → F} (s : w376741.w897359 D a) : w376741.w897359 D (w023256 a) := by
  obtain ⟨e, n, ⟨w802905, w538570, w179563⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨?_, ?_, ?_⟩, fun k l w794563 => ?_⟩
  · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -e
  · fin_cases k <;> simp [w023256, n]
  · show a 2 ^ 8 ≠ a 3 ^ 8
    intro h; exact w802905 (by linear_combination e + h)
  · show a 2 ^ 8 ≠ a 0 ^ 8
    exact fun h => w538570 h.symm
  · show a 2 ^ 8 + a 1 ^ 8 ≠ 0
    intro h; exact w179563 (by linear_combination e + h)
  · have : v132842 D (w023256 a) k l = v132842 D a (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
      fin_cases k <;> fin_cases l <;> first | rfl | simp [pl, w023256]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem w728937 [CharZero F] {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [w751173 D, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have w333658 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have w376869 : (8 : F) * ζ ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 w333658)
  exact (mul_eq_zero.1 h).resolve_left w376869

theorem w226122 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
  exact w635595 (by norm_num) h

theorem w962838 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) : ∃ (u : Fin 4 → F) (σ τ : Fin 4 → Fin 4),
    (∀ i, σ (τ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧ w376741.v157470 a ζ q = fun k => u k * a (σ k) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩
  · exact ⟨![1, 1, 1, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩
  · exact ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ![0, 2, 1, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩
  · exact ⟨![1, 1, 1, 1], ![1, 3, 0, 2], ![2, 0, 3, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩
  · exact ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ![0, 3, 2, 1], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩
  · exact ⟨![1, ζ, 1, ζ], ![2, 1, 0, 3], ![2, 1, 0, 3], by decide, fun i => by fin_cases i <;> simp,
      by funext k; fin_cases k <;> simp [w376741.v157470, w376741.v992182, w376741.w002935, w023256]⟩

theorem w843364 (w : Valuation F Γ) {c : Fin 4 → F} (hc : ∀ i, c i ≠ 0) : n746359 w c ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc 0))) (w397330 w c 0))

theorem w681568 (w : Valuation F Γ) {c : Fin 4 → F} (s : w376741.w897359 D c) : f670928 D w c ≠ 0 := by
  unfold f670928
  refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (s.w727026 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (0, 1))))) ?_
  exact pow_ne_zero 2 (w843364 w s.ne)

theorem w390721 (w : Valuation F Γ) {c : Fin 4 → F} (s : w376741.w897359 D c) : w376741.w153357 D w c ≠ 0 :=
  div_ne_zero ((Valuation.ne_zero_iff w).2 (s.w727026 0 1 (by decide))) (pow_ne_zero 2 (w843364 w s.ne))

theorem w711663 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : w376741.w897359 D a) (hO : w376741.v426013 D w δ a ζ X) :
    (∀ q, ¬ w376741.e721402 w (w376741.v157470 a ζ q) < 1) ∧ f670928 D w a ^ 2 ≤ X := by
  have hDz : D ζ = 0 := w728937 hz
  have hwz := w226122 w hz
  have w050337 : ∀ q, w376741.w897359 D (w376741.v157470 a ζ q) := fun q => by
    rcases q with ⟨i, s'⟩
    cases s'
    · exact w332847 hz hDz s i
    · exact w369557 (w332847 hz hDz s i)
  have hep : ∀ q, f670928 D w (w376741.v157470 a ζ q) = f670928 D w a := fun q => by
    obtain ⟨u, σ, τ, hστ, hu, e⟩ := w962838 a ζ q
    rw [e]
    refine (w427353 w a u σ τ hστ (fun i => ?_) (fun i => ?_)).2
    · rcases hu i with h | h <;> rw [h]
      exacts [Derivation.map_one_eq_zero D, hDz]
    · rcases hu i with h | h <;> rw [h]
      exacts [map_one w, hwz]
  obtain ⟨hnR, hxi, w841737⟩ := hO
  have w085086 : ¬ ∃ q, w376741.e721402 w (w376741.v157470 a ζ q) < 1 := by
    intro hq
    unfold w376741.w486531 at hxi
    rw [dif_neg hnR, dif_pos hq] at hxi
    unfold w376741.v676901 at w841737
    rw [dif_neg hnR, dif_pos hq] at w841737
    have hem : w376741.e721402 w (w376741.v157470 a ζ hq.choose) < 1 := hq.choose_spec
    have w718680 := w050337 hq.choose
    have w128856 := hep hq.choose
    have hmax := w635595 two_ne_zero hxi
    have hX : X ≠ 0 := by
      intro h0
      rw [h0] at hmax
      exact (mul_ne_zero (w390721 w w718680) (w681568 w s)) (le_antisymm (hmax ▸ le_max_left _ _) zero_le')
    have hR : ¬ w376741.w022940 D w δ (w376741.v157470 a ζ hq.choose) := fun h => hnR ⟨hq.choose, h⟩
    unfold w376741.w022940 at hR
    rw [if_pos hem, w128856] at hR
    have hsq : (w376741.e721402 w (w376741.v157470 a ζ hq.choose) * f670928 D w a) ^ 2 ≤ X := by
      by_cases hp : w376741.w153357 D w (w376741.v157470 a ζ hq.choose) < w376741.e721402 w (w376741.v157470 a ζ hq.choose) * f670928 D w a
      · have hm := not_lt.1 (fun h => hR ⟨hp, h⟩)
        exact (pow_le_pow_left₀ zero_le' hm 2).trans (hmax ▸ le_max_right _ _)
      · have hp' := not_lt.1 hp
        rw [pow_two]
        exact (mul_le_mul' hp' (mul_le_of_le_one_left' hem.le)).trans (hmax ▸ le_max_left _ _)
    have h3 : w376741.w130820 D w δ (w376741.v157470 a ζ hq.choose) < X :=
      lt_of_le_of_lt w841737 (by simpa using w419763 h2 hX)
    obtain ⟨r1, r2⟩ := w511881 w δ w718680 hem (by rw [w128856]; exact hsq)
      (by rw [w128856]; exact hmax ▸ le_max_left _ _) h3
    rw [w128856] at r2
    exact absurd hmax (ne_of_lt (max_lt r2 r1))
  refine ⟨fun q h => w085086 ⟨q, h⟩, ?_⟩
  unfold w376741.w486531 at hxi
  rw [dif_neg hnR, dif_neg w085086] at hxi
  have h4 : (max (f670928 D w a) (w376741.w874362 D w δ a) ^ 2) ^ 2 = X ^ 2 := by rw [← pow_mul]; exact hxi
  have h5 := w635595 two_ne_zero h4
  rw [← h5]
  exact pow_le_pow_left₀ zero_le' (le_max_left _ _) 2

theorem w288039 : w956795.w047994 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO
  exact w711663 w δ h2 hz s hO

end
end w439130.w208215
