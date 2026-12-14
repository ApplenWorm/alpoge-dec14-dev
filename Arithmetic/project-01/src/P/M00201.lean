import P.M12966

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w145178

theorem w657401 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : v174850 dep) :
    ∑ l, w731930 p b l = Finsupp.weight (fun v : v973332 dep => p ^ v.1.2) b := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

theorem w892522 {p m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (I : v174850 fun _ : κ => m + 1) :
    (Γ - 2 * m) * ∑ l, w731930 p I l ≤ index p m Γ I := by
  rw [w657401]
  simp only [index, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  calc (Γ - 2 * m) * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * (Γ - 2 * m)) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))


theorem w091123 {s r : ℕ} {φ : Type} (P : w308973 s r φ) {p m W T θ g : ℕ} (hnum : P.w626514 W T θ g)
    (I : v174850 fun _ : Fin (s + r) => m + 1) (hN : ∑ k, w731930 p I k ≤ ((s + r - 1) * T + 3) * p ^ m) :
    P.w405588 p m T P.j₁ I := by
  obtain ⟨hj1, hjs, -, -, -, -, a, ha, hG⟩ := hnum
  unfold w308973.w405588
  by_cases h1 : ∃ k, T * p ^ m ≤ w731930 p I k
  · exact Or.inl h1
  by_cases h2 : ∑ k : Fin (s + r) with P.j₁ ≤ k.val, w731930 p I k + P.y P.j₁ * p ^ m < (s + r - P.j₁) * T * p ^ m
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  push Not at h1 h2
  set q := p ^ m with hq
  set L := Finset.univ.filter fun k : Fin (s + r) => k.val < P.j₁ with hL
  set U := Finset.univ.filter fun k : Fin (s + r) => P.j₁ ≤ k.val with hU
  have hLc : L.card = P.j₁ := by rw [hL, Fin.card_filter_val_lt]; omega
  have w844436 : U = Finset.univ.filter fun k : Fin (s + r) => ¬ k.val < P.j₁ := by
    rw [hU]; simp only [not_lt]
  have hUc : U.card = s + r - P.j₁ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (s + r))))
      (fun k : Fin (s + r) => k.val < P.j₁)
    rw [← hL, ← w844436, hLc, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsplit : ∑ k ∈ L, w731930 p I k + ∑ k ∈ U, w731930 p I k = ∑ k, w731930 p I k := by
    rw [w844436, hL]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  set X : ℤ := ∑ k ∈ L, ((T * q : ℕ) - (w731930 p I k : ℤ)) with w836095
  have hX : X = (P.j₁ : ℤ) * T * q - ∑ k ∈ L, (w731930 p I k : ℤ) := by
    rw [w836095, Finset.sum_sub_distrib, Finset.sum_const, hLc]; push_cast; ring
  have w035229 : ((T : ℤ) - 3 - P.y P.j₁) * q ≤ X := by
    have e1 : ((∑ k ∈ L, w731930 p I k : ℕ) : ℤ) + ((∑ k ∈ U, w731930 p I k : ℕ) : ℤ) = ((∑ k, w731930 p I k : ℕ) : ℤ) := by
      exact_mod_cast hsplit
    have e2 : ((s + r - P.j₁) * T * q : ℕ) ≤ ((∑ k ∈ U, w731930 p I k + P.y P.j₁ * q : ℕ) : ℤ) := by
      exact_mod_cast h2
    have w694113 : ((∑ k, w731930 p I k : ℕ) : ℤ) ≤ (((s + r - 1) * T + 3) * q : ℕ) := by exact_mod_cast hN
    have c1 : ((s + r - P.j₁ : ℕ) : ℤ) = (s : ℤ) + r - P.j₁ := by push_cast [show P.j₁ ≤ s + r by omega]; ring
    have c2 : ((s + r - 1 : ℕ) : ℤ) = (s : ℤ) + r - 1 := by push_cast [show 1 ≤ s + r by omega]; ring
    push_cast [c1, c2] at e1 e2 w694113
    rw [hX]
    linarith
  have hsum : ∑ k, ((P.σ P.j₁ k : ℤ) * w731930 p I k) =
      (T * q : ℤ) * ∑ k, (P.σ P.j₁ k : ℤ) - ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; push_cast; ring_nf
  have w800715 : (a : ℤ) * X ≤ ∑ k, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
    have hnn : ∀ k, (0 : ℤ) ≤ (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := fun k => by
      have := h1 k; push_cast; nlinarith
    calc (a : ℤ) * X = ∑ k ∈ L, (a : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by rw [w836095, Finset.mul_sum]
      _ ≤ ∑ k ∈ L, (P.σ P.j₁ k : ℤ) * ((T * q : ℕ) - (w731930 p I k : ℤ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k.val < P.j₁ := (Finset.mem_filter.1 hk).2
        have := h1 k
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha k hk') (by push_cast; linarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have w190203 : (0 : ℤ) ≤ q := by positivity
  have h3 : (a : ℤ) * (((T : ℤ) - 3 - P.y P.j₁) * q) ≤ a * X := mul_le_mul_of_nonneg_left w035229 ha0
  have hG' : ((T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a : ℕ) : ℤ) * q ≤
      ((P.G P.j₁ + T * a : ℕ) : ℤ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hG) w190203
  zify
  push_cast at hG' hsum w800715 ⊢
  rw [hsum]
  linarith

theorem w235815 {p m D T Γ θ' n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (hD : D + 1 ≤ T)
    (hΓ : Γ = w444973 m D n) (hθ : θ' ≤ w096844 m D n) (I : v174850 fun _ : κ => m + 1)
    (hI : index p m Γ I < (θ' + 1) * p ^ m) : ∑ k, w731930 p I k ≤ ((n - 1) * T + 3) * p ^ m := by
  set E := (n - 1) * (D + 1) with hE
  have hsplit : 2 * m * (E + 3) = 2 * m * (E + 2) + 2 * m := by ring
  have hG : Γ - 2 * m = 2 * m * (E + 2) + 2 := by
    rw [hΓ, w444973, ← hE, hsplit]; omega
  have hlast : θ' + 1 ≤ (E + 3) * (Γ - 2 * m) := by
    have h0 : θ' + 1 ≤ Γ * (E + 1) + 1 := by
      have : w096844 m D n = Γ * (E + 1) := by rw [w096844, hΓ]
      omega
    have w994983 : Γ = 2 * m * (E + 3) + 2 := by rw [hΓ, w444973]
    rw [hG]
    refine h0.trans ?_
    rw [w994983]
    nlinarith
  have h1 := w892522 (p := p) (Γ := Γ) I
  have h2 : (Γ - 2 * m) * ∑ k, w731930 p I k < (Γ - 2 * m) * ((E + 3) * p ^ m) := by
    calc (Γ - 2 * m) * ∑ k, w731930 p I k < (θ' + 1) * p ^ m := lt_of_le_of_lt h1 hI
      _ ≤ (E + 3) * (Γ - 2 * m) * p ^ m := Nat.mul_le_mul_right _ hlast
      _ = (Γ - 2 * m) * ((E + 3) * p ^ m) := by ring
  have h3 := (Nat.lt_of_mul_lt_mul_left h2).le
  refine h3.trans (Nat.mul_le_mul_right _ ?_)
  have : E ≤ (n - 1) * T := Nat.mul_le_mul_left _ hD
  omega

theorem w713612 {g k θ' : ℕ} (hk : θ' ≤ k) : (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : (g + 2) ^ 3 ≤ (g + k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : θ' + 1 ≤ (g + k + 2) ^ 2 := le_trans (by omega : θ' + 1 ≤ g + k + 2) (Nat.le_self_pow (by norm_num) _)
  calc (g + 2) ^ 3 * (θ' + 1) ≤ (g + k + 2) ^ 3 * (g + k + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (g + k + 2) ^ 5 := by rw [← pow_add]

end w145178

open w145178 in
theorem w785518 : w145178 := by
  intro w862524 w274997 w287946 w285079 hFI p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 hC hΓ hθ hk w225853 I hI
  have hjs : P.j₁ ≤ s := hC.w849280.2.1
  obtain ⟨M, -, w624850, w639052⟩ := hFI p m D W T θ B e t g K S η s r φ P ρ Q z w ⟨P.j₁, by omega⟩ hC
  have w875768 : P.w046266 z P.j₁ * M = 1 := w624850
  have w712572 : 2 * m + 1 ≤ Γ := by
    have : 2 * m ≤ 2 * m * ((s + r - 1) * (D + 1) + 3) := Nat.le_mul_of_pos_right _ (by omega)
    rw [hΓ, w444973]; omega
  obtain ⟨w229605, w406952, w000881⟩ := w274997 p m Γ K (Fin (s + r)) (Fin s ⊕ Fin r) (by omega)
  have w800729 : (shift p m z.x Q).coeff I = (w578634 p m z.x (P.w046266 z P.j₁ * M) Q).coeff I := by
    rw [w875768, w287946]
  rw [w800729, (w000881 S M I).1 _ z.x (P.w046266 z P.j₁) Q]
  refine Submodule.sum_mem _ fun I' _ => ?_
  by_cases h0 : w229605 I' I = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h0)
  obtain ⟨-, -, hind⟩ := w406952 I' I b hb
  have hI' : index p m Γ I' < (θ' + 1) * p ^ m := by omega
  have hmem : (w578634 p m z.x (P.w046266 z P.j₁) Q).coeff I' ∈ 𝔅 :=
    w225853 ⟨I', hI', w091123 P hC.w849280 I' (w235815 hC.degree_lt hΓ hθ I' hI'), rfl⟩
  have w868156 : ∑ l, w731930 p I l ≤ (θ' + 1) * p ^ m := by
    have := w892522 (p := p) (Γ := Γ) I
    have h1 : 1 ≤ Γ - 2 * m := by omega
    nlinarith
  have hd : w229605 I' I ∈ w271546 p _ K 1 ((θ' + 1 : ℕ) : ℝ) := by
    refine w285079 p m K (Fin (s + r) × (Fin s ⊕ Fin r)) (w229605 I' I) (θ' + 1) fun b' hb' => ?_
    obtain ⟨-, w895881, -⟩ := w406952 I' I b' hb'
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [w895881] using w868156
  have hJ1 : ev K _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) (w229605 I' I) ∈
      w714333 p K (m + 1) (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2) ((θ' + 1 : ℕ) : ℝ) :=
    Submodule.mem_map_of_mem hd
  have hJ2 := (w862524 p K (m + 1) η S w).2.2.2.2.2.2.2 _ (fun q : Fin (s + r) × (Fin s ⊕ Fin r) => M q.1 q.2)
    ((g + 2) ^ 3) ((θ' + 1 : ℕ) : ℝ) (fun q => w639052 q.1 q.2) hJ1
  have hle : (((g + 2) ^ 3 : ℕ) : ℝ) * ((θ' + 1 : ℕ) : ℝ) ≤ (((g + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast w713612 (by omega)
  exact Submodule.mul_mem_mul hmem ((w862524 p K (m + 1) η S w).1 hle hJ2)

end w439130.w078010
