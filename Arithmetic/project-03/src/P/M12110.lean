module
public import P.M24331

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130

private theorem w135669 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w826001 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → v129527 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : w271546 p (fun _ : ι => n) K 1 k ≤ w271546 p (fun _ : ι => n) K 1 k' :=
      w135669 (by exact_mod_cast hk)
    have h0 : w783971 p K n k r ≤ w783971 p K n k' r := by
      unfold w783971
      exact Submodule.map_mono (inf_le_inf_left _ (w135669 (by exact_mod_cast hk)))
    have ih := w826001 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (w135669 (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem w786542 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 1 := by
  classical
  have := Fintype.ofFinite ι
  have h := w952297 (p := p) (dep := fun _ : ι => 2) (K := w080701.w702044 p)
    (fun _ => by norm_num) (isHomogeneous_X (w080701.w702044 p) u)
  exact w606670.2 fun a ha => by rw [w423200.1 h a ha]; norm_num

private theorem w858392 {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (w513829 : 0 ≤ J) (u : ι) :
    v665907 K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [v023688] using w513829

private theorem w091138 {x : ℤ} {N : ℕ} (h : |x| ≤ N) : v023688 x ≤ N := by
  have h1 : |(x : ℝ)| ≤ N := by rw [← Int.cast_abs]; exact_mod_cast h
  unfold v023688
  calc Real.log (max 1 |(x : ℝ)|) ≤ max 1 |(x : ℝ)| - 1 :=
        Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ N := by
      rcases le_total 1 |(x : ℝ)| with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; simp

private theorem w888144 {ι : Type} [Fintype ι] [DecidableEq ι] {V : v897773 ι}
    {N N' : ℕ} (h : V.w016848 N) (hN : N ≤ N') : V.w016848 N' :=
  ⟨h.1.trans hN, fun i => ⟨(h.2.1 i).1.trans hN,
      fun a => ((h.2.1 i).2 a).trans (by exact_mod_cast hN)⟩,
    h.2.2.1.trans hN, fun a => (h.2.2.2 a).trans (by exact_mod_cast hN)⟩

private def w000222 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

private def w353322 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (w000222 T k₁ N) + 1) * (n + 1) + 1

private def w160667 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (w000222 T k₁ N) (w353322 C₀ T k₁ N n) + w353322 C₀ T k₁ N n + p₀ N (N + 1) +
    p₁ (w000222 T k₁ N) + 2 * N + 2

private def w465075 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (w160667 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

private theorem w078316 {B : ℕ → ℕ} {T k₁ p₀ k' : ℕ → ℕ → ℕ}
    {C₀ p₁ : ℕ → ℕ} (w010438 : Computable B) (w908345 : Computable₂ T) (w439570 : Computable₂ k₁)
    (w682076 : Computable₂ p₀) (w696324 : Computable C₀) (w018823 : Computable p₁) (w452164 : Computable₂ k') :
    Computable₂ (w465075 B T k₁ p₀ C₀ p₁ k') := by
  have hN : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have hn : Computable fun q : ℕ × ℕ => q.2 := Computable.snd
  have hN1 : Computable fun q : ℕ × ℕ => q.1 + 1 := w947723 hN (w004186 1)
  have hS : Computable fun q : ℕ × ℕ => w000222 T k₁ q.1 :=
    w947723 (w947723 hN1 (w908345.comp hN hN1)) (w439570.comp hN hN1)
  have ha : Computable fun q : ℕ × ℕ => w353322 C₀ T k₁ q.1 q.2 :=
    w947723 (w040872 (w947723 (w696324.comp hS) (w004186 1)) (w947723 hn (w004186 1))) (w004186 1)
  have hK : Computable fun q : ℕ × ℕ => w160667 T k₁ p₀ C₀ p₁ k' q.1 q.2 :=
    w947723 (w947723 (w947723 (w947723 (w947723 (w947723 hN (w452164.comp hS ha)) ha) (w682076.comp hN hN1))
      (w018823.comp hS)) (w040872 (w004186 2) hN)) (w004186 2)
  exact w947723 (w040872 (w010438.comp hK) hN1) (w004186 1)

theorem w087669 : w410269 := by
  intro B w010438 w170365 w573414 w164660
  obtain ⟨T, k₁, p₀, w908345, w439570, w682076, w513829⟩ := w573414
  obtain ⟨C₀, p₁, k', w696324, w018823, w452164, hT⟩ := w164660
  refine ⟨w465075 B T k₁ p₀ C₀ p₁ k',
    w078316 w010438 w908345 w439570 w682076 w696324 w018823 w452164, ?_⟩
  intro ι _ _ V N k n hprim hV hk w844260 J z τ u γ M hJ₀ hτ hz hzu hγ hM w779513 w354958 hP
  set N' := w000222 T k₁ N with hN'
  set a := w353322 C₀ T k₁ N n with ha
  set K := w160667 T k₁ p₀ C₀ p₁ k' N n with hK
  have w690713 : N' = N + 1 + T N (N + 1) + k₁ N (N + 1) := rfl
  have w692773 : a = (C₀ N' + 1) * (n + 1) + 1 := rfl
  have w423438 : K = N + k' N' a + a + p₀ N (N + 1) + p₁ N' + 2 * N + 2 := rfl
  have w285666 : ((w465075 B T k₁ p₀ C₀ p₁ k' N n : ℕ) : ℝ) = (B K : ℝ) * (N + 1) + 1 := by
    simp only [w465075, hK]; push_cast; ring
  rw [w285666] at hJ₀
  have ha0 : 0 < a := by omega
  have hcard : Fintype.card ι ≤ N := hV.1
  have w623329 : Fintype.card V.dependent ≤ N := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ _).trans hcard
  set C : ℝ := (C₀ N' : ℝ) with hC
  have w200222 : C + 1 ≤ a * (1 / (n + 1 : ℝ)) := by
    rw [w692773, mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ B K := Nat.cast_nonneg _
  have w517688 : (B K : ℝ) ≤ J := by nlinarith
  have w139048 : (B K : ℝ) * N ≤ J := by nlinarith
  have hJ1 : 1 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hQ := w170365 ι V.dependent Unit 2 1 K (by omega) (by omega) (by simp; omega) (by norm_num)
    (by omega) (by omega)
  by_contra hlt
  push Not at hlt
  have w472424 : ∀ i, v665907 K (B K) J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨(hV.2.1 i).1.trans (by omega), fun m => ?_⟩, hz i⟩
    calc (B K : ℝ) * v023688 ((V.eqn i).coeff m) ≤ B K * N :=
          mul_le_mul_of_nonneg_left (w091138 ((hV.2.1 i).2 m)) hB0
      _ ≤ J := w139048
  have w922105 : v023688 (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have w502249 : a * γ + C + 1 / (K : ℝ) ≤ a * (v023688 (z u) / J) := by
    have h1 : γ + 1 / (n + 1 : ℝ) < v023688 (z u) / J := by rw [lt_div_iff₀ w632629]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + 1 / (n + 1 : ℝ)) ≤ a * (v023688 (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, w729626, w344882, w532567⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M w517688 (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) w472424
    (fun j _ => ⟨fun _ => ⟨w858392 K (B K) (by omega) w632629.le u, show a ≤ K by omega,
        by simpa using hzu, by simpa using w922105⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using w502249⟩)
    hM (w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) w632629.le))
  have w290670 : (k : ℝ) ≤ N := by exact_mod_cast w844260
  obtain ⟨P, R, w248363, w937202, w116809, hPz, hPR⟩ := hP p (by omega) w729626
  have hA : P - w199037 p _ _ (X u) * R ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 ((N + 1 : ℕ) : ℝ) := by
    refine Submodule.sub_mem _ (w135669 (by push_cast; linarith) w248363) ?_
    exact w135669 (by push_cast; linarith) (w294710 (w786542 p u) w937202)
  obtain ⟨B', hB', w979556⟩ := w513829 ι V N (N + 1) hprim hV p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => w729626 (h.trans w779513)
  obtain ⟨P', hP', w535245⟩ := hT ι V N' N (T N (N + 1)) (k₁ N (N + 1))
    (w888144 hV (by omega)) (by omega) (by omega) (by omega) a ha0 p
    (max_lt (by omega) (by omega)) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B' (w135669 (by exact_mod_cast w844260) w248363) (w135669 (by exact_mod_cast w844260) w937202)
    w116809 hB' w979556 z hz hΔ hPz
  apply w535245
  apply w532567
  have hmono := w826001 p (w080701.w702044 p) 2 (show k' N' a ≤ K by omega) (V.v064536 p) τ
    (γ := fun _ => a * γ + (C₀ N' : ℝ)) (γ' := fun _ => a * γ + C) (fun _ => le_rfl)
    (fun _ (_ : Unit) => w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end w439130.w611278
