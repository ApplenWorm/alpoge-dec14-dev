module
public import P.M90199
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix
open scoped Nat

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w231464 {σ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := by
  simp [v992012]

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : w854558 g y x)
    (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := h
  exact ⟨H, hH, w586498 hB hg, hz⟩

theorem w590140 {E : w198150} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : E.w889322 g w) (hg : g ≤ g') :
    E.w889322 g' w :=
  ⟨h.1.trans hg, h.2.1.trans hg, fun l => w968506 (h.2.2 l) hg⟩

theorem w880652 {ι K : Type} [Field K] [CharZero K] (w : ι → K) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ gen w := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    simpa using mul_mem hp (IntermediateField.subset_adjoin ℚ (Set.range w) ⟨i, rfl⟩)

theorem w781894 {ι K : Type} [Field K] [CharZero K] (w : ι → K) {z : K}
    (hz : z ∈ w978860 w) : ∃ d : ℕ, 0 < d ∧ ∃ P : MvPolynomial ι ℤ, (d : K) * z = aeval w P := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, X i, by simp⟩
  | algebraMap r =>
    refine ⟨r.den, r.den_pos, C r.num, ?_⟩
    have h : ((r.den : ℚ) * r : ℚ) = r.num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num r
    have h' := congrArg (fun q : ℚ => (q : K)) h
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at h'
    simpa [Algebra.algebraMap_eq_smul_one, Rat.smul_def] using h'
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, C (d₂ : ℤ) * P₁ + C (d₁ : ℤ) * P₂, ?_⟩
    simp only [map_add, map_mul, map_natCast, Nat.cast_mul]
    linear_combination (d₂ : K) * e₁ + (d₁ : K) * e₂
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, P₂, e₂⟩ := hy
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, P₁ * P₂, ?_⟩
    simp only [map_mul, Nat.cast_mul]
    linear_combination ((d₂ : K) * y) * e₁ + aeval w P₁ * e₂

private theorem w387302 {ι κ K : Type} [Fintype κ] [Field K] [CharZero K] (w : ι → K)
    (a : κ → w978860 w) : ∃ D : ℕ, 0 < D ∧ ∃ P : κ → MvPolynomial ι ℤ, ∀ j, (D : K) * a j = aeval w (P j) := by
  choose d hd P hP using fun j => w781894 w (a j).2
  classical
  refine ⟨∏ j, d j, Finset.prod_pos fun j _ => hd j, fun j => C (((∏ j, d j) / d j : ℕ) : ℤ) * P j, fun j => ?_⟩
  have hdvd : d j ∣ ∏ j, d j := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hcast : ((((∏ j, d j) / d j : ℕ)) : K) * (d j : K) = ((∏ j, d j : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  simp only [map_mul, map_natCast, ← hP j]
  rw [← hcast, mul_assoc]

theorem w945493 : w988212 := by
  intro G G' hL w149453 w831082 w505907
  have hG : w767388 G := hL.1
  have w065958 : v129817 G := w149453.2.2.1
  intro E g ι κ μ _ _ _ w v x hw w573381 hx hκ ⟨a, ha⟩
  classical
  let v' : Option κ × μ → E.K := fun p => p.1.elim (x p.2) fun j => v (j, p.2)
  have w839725 : g < G g := hG.v269580 g
  have w461372 : E.w889322 (G g) v' := by
    refine ⟨hw.1.trans w839725.le, ?_, ?_⟩
    · have h1 : card (κ × μ) ≤ g := w573381.2.1
      have h2 : card μ ≤ g := hx.2.1
      have h3 : g + g ≤ G g := by simpa using hG.v707039 (i := 0) (b := g) le_rfl le_rfl
      simp only [card_prod, card_option] at h1 ⊢
      nlinarith
    · rintro ⟨_ | j, s⟩
      · exact w968506 (hx.2.2 s) w839725.le
      · exact w968506 (w573381.2.2 (j, s)) w839725.le
  obtain ⟨m, A, hA, hiff⟩ := w505907 E (G g) ι (Option κ) μ w v' (w590140 hw w839725.le) w461372
    (by simp only [card_option]; omega)
  obtain ⟨f, hf, hgen⟩ := w831082 E (G g) ι w (w590140 hw w839725.le)
  have w908846 : ∀ i, ∑ j : κ, aeval w (A i (some j)) * (a j : E.K) = aeval w (A i none) := by
    have hmem : ∀ o : Option κ, (o.elim (-1) fun j => (a j : E.K)) ∈ gen w := by
      rintro (_ | j)
      · exact neg_mem (one_mem _)
      · exact IntermediateField.algebra_adjoin_le_adjoin ℚ _ (a j).2
    have w050337 := (hiff _ hmem).1 fun s => by simp [v', Fintype.sum_option, ha s]
    intro i
    have hi := w050337 i
    simp only [Fintype.sum_option, Option.elim] at hi
    linear_combination hi
  obtain ⟨D, hD, P, hP⟩ := w387302 w a
  let F : Fin m → MvPolynomial ι ℤ := fun i => ∑ j, A i (some j) * P j - (D : MvPolynomial ι ℤ) * A i none
  have w267664 : ∀ i, F i ∈ v064536 w := by
    intro i
    rw [RingHom.mem_ker]
    simp only [F, map_sub, map_sum, map_mul, map_natCast, ← hP]
    rw [← w908846 i, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose e he using fun i => hgen (F i) (w267664 i)
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (he i)
  let M : Matrix (Fin m) (κ ⊕ Fin m × Fin (G (G g))) (MvPolynomial ι ℤ) :=
    Matrix.of fun i col => Sum.elim (fun j => A i (some j)) (fun p => if p.1 = i then f p.2 else 0) col
  let b : Fin m → MvPolynomial ι ℤ := fun i => A i none
  have hn2 : (G (G g) + 2) ^ 2 ≤ G (G (G g)) := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 (G (G g)))
  have w740289 : v721114 (G (G (G g))) M := by
    refine ⟨?_, ?_⟩
    · have h := hA.1
      simp only [card_sum, card_prod, card_fin, card_option] at h ⊢
      have hm : m ≤ (G (G g)) := by omega
      nlinarith [Nat.mul_le_mul_right (G (G g)) hm]
    · rintro i (j | ⟨i', k⟩)
      · exact w586498 (hA.2 i (some j)) (hG.v269580 (G (G g))).le
      · simp only [M, Matrix.of_apply, Sum.elim_inr]
        split_ifs
        · exact w586498 (hf k).2 (hG.v269580 (G (G g))).le
        · exact w231464 _
  have hb : ∀ i, v992012 (G (G (G g))) (b i) := fun i => w586498 (hA.2 i none) (hG.v269580 (G (G g))).le
  have w108059 : ∃ y, M.map (w110843 ℚ) *ᵥ y = w110843 ℚ ∘ b := by
    refine ⟨Sum.elim (fun j => C (1 / (D : ℚ)) * w110843 ℚ (P j))
      (fun p => -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e p.1 : ℕ) : ℚ))) * w110843 ℚ (c p.1 p.2))), ?_⟩
    funext i
    have hFi : w110843 ℚ (F i) = ∑ j, w110843 ℚ (A i (some j)) * w110843 ℚ (P j) -
        (D : MvPolynomial ι ℚ) * w110843 ℚ (A i none) := by
      simp only [F, map_sub, map_sum, map_mul, map_natCast]
    have hci : ∑ k, w110843 ℚ (c i k) * w110843 ℚ (f k) =
        (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) * w110843 ℚ (F i) := by
      have h := congrArg (w110843 ℚ) (hc i)
      simp only [map_sum, map_mul, nsmul_eq_mul, map_natCast] at h
      exact h
    have hCD : C (1 / (D : ℚ)) * (D : MvPolynomial ι ℚ) = 1 := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul, one_div, inv_mul_cancel₀ (by positivity), C_1]
    have hE : C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * (((G (G g)) ! ^ e i : ℕ) : MvPolynomial ι ℚ) =
        C (1 / (D : ℚ)) := by
      rw [← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), ← C_mul]
      congr 1
      have : (((G (G g)) ! ^ e i : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
    simp only [mulVec, dotProduct, Matrix.map_apply, M, b, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_prod_type, Function.comp_apply, apply_ite (w110843 ℚ), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hFi] at hci
    have hX : ∑ j, w110843 ℚ (A i (some j)) * (C (1 / (D : ℚ)) * w110843 ℚ (P j)) =
        C (1 / (D : ℚ)) * ∑ j, w110843 ℚ (A i (some j)) * w110843 ℚ (P j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hY : ∑ k, w110843 ℚ (f k) * -(C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * w110843 ℚ (c i k)) =
        -C (1 / ((D : ℚ) * (((G (G g)) ! ^ e i : ℕ) : ℚ))) * ∑ k, w110843 ℚ (c i k) * w110843 ℚ (f k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hX, hY, hci]
    linear_combination ((D : MvPolynomial ι ℚ) * w110843 ℚ (A i none) -
      ∑ j, w110843 ℚ (A i (some j)) * w110843 ℚ (P j)) * hE + w110843 ℚ (A i none) * hCD
  obtain ⟨N, y, hN, w729679, w310462, hy⟩ := w065958 (G (G (G g))) ι (Fin m) (κ ⊕ Fin m × Fin (G (G g))) M b w740289 hb w108059
  have hle : ∀ t, t ≤ G (G (G (G g))) → t ≤ G' g := fun t ht => hL.le (i := 4) (b := g) ht (by norm_num)
  refine ⟨N, fun j => y (Sum.inl j), hN, hle N w729679, fun j => w586498 (w310462 _) (hle _ le_rfl), ?_⟩
  have hz : ∀ i, ∑ j : κ, aeval w (A i (some j)) * aeval w (y (Sum.inl j)) = (N : E.K) * aeval w (A i none) := by
    intro i
    have h := congrArg (aeval w) (congrFun hy i)
    have h0 : ∀ p : Fin m × Fin (G (G g)), aeval w (M i (Sum.inr p)) = 0 := by
      rintro ⟨i', k⟩
      simp only [M, Matrix.of_apply, Sum.elim_inr]
      split_ifs
      · exact RingHom.mem_ker.1 (hf k).1
      · exact map_zero _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, map_add, map_sum, map_mul, h0, zero_mul,
      Finset.sum_const_zero, add_zero, Pi.smul_apply, nsmul_eq_mul] at h
    simpa [M, b] using h
  have w455385 : ∀ o : Option κ, (o.elim (-(N : E.K)) fun j => aeval w (y (Sum.inl j))) ∈ gen w := by
    rintro (_ | j)
    · exact neg_mem (natCast_mem _ N)
    · exact w880652 w _
  have hs := (hiff _ w455385).2 fun i => by
    simp only [Fintype.sum_option, Option.elim]
    rw [hz i]
    ring
  intro s
  have h := hs s
  simp only [Fintype.sum_option, Option.elim, v'] at h
  linear_combination (-1 : E.K) * h

end w439130.w364882
