import P.M49265

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem w258852 {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem w190236 {V : Type} (S : V → v895175 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, v468383 K (S x).w579066) (hcov : ∀ w ∈ v878938 K t, ∃ x, (S x).w579066.IsEquiv w)
    (h : ∀ x, (∃ w ∈ v878938 K t, (S x).w579066.IsEquiv w) → (S x).w579066 g ≤ (S x).w579066 (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).w579066 (ι c) ≤ (S x).w579066 (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem w303221 {V : Type} [Finite V] (S : V → v895175 2 K F D) {t g : F}
    (hN : ∀ x, v468383 K (S x).w579066) (hcov : ∀ w ∈ v878938 K t, ∃ x, (S x).w579066.IsEquiv w)
    (h : ∀ x, (∃ w ∈ v878938 K t, (S x).w579066.IsEquiv w) → (S x).w579066 g < 1) :
    v574918 K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ v878938 K t, (S x).w579066.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have w911673 := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at w911673
          exact absurd h1 (not_lt.2 w911673)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ v878938 K t, (S x).w579066.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).w579066 g ≤ (S x).w579066 (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem w397330 (i : Fin 4) : v (a i) ≤ n746359 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem w279747 : ∃ i, v (a i) = n746359 v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem w857083 : n746359 v (w023256 a) = n746359 v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := w279747 v (w023256 a)
    rw [← hi]
    fin_cases i <;> simp [w023256] <;> exact w397330 v a _
  · obtain ⟨i, hi⟩ := w279747 v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, w023256 a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact w397330 v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem w046682 {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have w755455 : v x = M := h.symm.trans hmax
    have w167360 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨w755455, e⟩)
    have w376869 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, w755455]; exact pow_lt_pow_left₀ w167360 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v w376869, map_pow, w755455] at hs
    exact lt_irrefl _ hs
  · have w167360 : v y = M := h.symm.trans hmax
    have w755455 : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, w167360⟩)
    have w376869 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, w167360]; exact pow_lt_pow_left₀ w755455 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v w376869, map_pow, w167360] at hs
    exact lt_irrefl _ hs

theorem w629706 {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem w182369 {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem w143228 {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (w713276 : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : w376741.w022940 D v δ (w376741.v992182 s a)) :
    (∀ i, v (a i) = n746359 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 := by
  have hle := w397330 v a
  have hM : n746359 v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (w713276 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, w802658⟩ := w279747 v a
  have w021631 : ¬ max (v (a 0)) (v (a 1)) < n746359 v a := by
    intro h
    have h0 : v (a 0) < n746359 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < n746359 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < n746359 v a := h13 ▸ h1
    have h2 : v (a 2) < n746359 v a := w182369 v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact w629706 v h0 h3 h1)
    fin_cases i0 <;> simp at w802658 <;> simp_all
  have w810540 : ¬ max (v (a 2)) (v (a 3)) < n746359 v a := by
    intro h
    have h2 : v (a 2) < n746359 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < n746359 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < n746359 v a := h13 ▸ h3
    have h0 : v (a 0) < n746359 v a := w182369 v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact w629706 v h1 h2 h3)
    fin_cases i0 <;> simp at w802658 <;> simp_all
  have w628058 : max (v (a 0)) (v (a 1)) = n746359 v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 w021631)
  have w052495 : max (v (a 2)) (v (a 3)) = n746359 v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 w810540)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 → (∀ i, v (a i) = n746359 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := w046682 v hM w628058 h3
    obtain ⟨p2, w042049⟩ := w046682 v hM w052495 (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < n746359 v a := zero_lt_iff.2 hM
  have w641368 : 0 < n746359 v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : w376741.v992182 false a = a := by simp [w376741.v992182]
    rw [hs] at hR
    unfold w376741.w022940 at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [w376741.e721402] using hem)) w021631
    · apply fin
      have := hR.2.1
      simp only [w376741.o097893, w376741.v641011] at this
      exact (div_lt_one₀ w641368).1 this
  · have hs : w376741.v992182 true a = w023256 a := by simp [w376741.v992182]
    rw [hs] at hR
    unfold w376741.w022940 at hR
    have hA := w857083 v a
    split_ifs at hR with hem
    · simp only [w376741.e721402, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [w023256] using hem)) w810540
    · apply fin
      have := hR.2.1
      simp only [w376741.o097893, w376741.v641011, hA] at this
      rw [← e2]
      exact (div_lt_one₀ w641368).1 (by simpa [w023256] using this)

end
end w439130.w208215
