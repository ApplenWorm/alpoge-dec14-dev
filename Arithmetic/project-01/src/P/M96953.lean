import P.M46716
set_option autoImplicit false

namespace w740347.w886707
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal
noncomputable section
variable {σ : w816080}

theorem w036759 {S : Set σ.Q} (h : ∀ a ∈ S, σ.w868153 ![1, a] ≠ ⊤) {a : σ.Q} (ha : a ∈ adjoin ℚ S) : σ.w868153 ![1, a] ≠ ⊤ := by
  have k : ∀ {a b c g : σ.Q}, σ.w868153 ![1, a] ≠ ⊤ → σ.w868153 ![1, b] ≠ ⊤ → g ≠ 0 → (∀ O : ValuationSubring σ.Q,
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) → σ.w868153 ![1, c] ≠ ⊤ :=
    fun p q w586492 e => ne_top_of_le_ne_top (add_ne_top.2 ⟨p, q⟩) (σ.w459921 w586492 fun O _ => e O)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => simpa only [map_ratCast, eq_ratCast] using (σ.w535574 (q : w687479)).2.2
  | add a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add a b).trans (max_le
        (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))))
  | inv a _ p =>
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    exact k p p a0 fun O => by
      rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ((map_ne_zero _).2 a0), max_comm]
      exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _)
  | mul a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul, O.valuation.map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
theorem w704711 (D : w161820 σ) {a : σ.Q} (ha : a ∈ D.E) : σ.w868153 ![1, a] ≠ ⊤ := w036759 (by
  rintro _ ⟨p, rfl⟩
  exact ne_top_of_le_ne_top (D.one.trans_ne one_ne_top) (σ.w017567
    (fun e => one_ne_zero (congrFun e 0)) (Fin.forall_fin_two.2 ⟨⟨(p.1, 0), (D.mem p.1).2.symm⟩, p, rfl⟩))) ha
theorem v570682 {Ω ι : Type} [Field Ω] [Fintype ι] (O : ValuationSubring Ω) {G : MvPolynomial ι Ω} {t : ℕ} (h : G.IsHomogeneous t)
    (z : ι → Ω) (w : Ω) {d} (hd : ∀ α ∈ G.support, O.valuation (G.coeff α * w) ≤ d) :
    O.valuation (aeval z G * w) ≤ w874281 O z ^ t * d := by
  rw [show aeval z G = eval z G from rfl, eval_eq', Finset.sum_mul]
  refine O.valuation.map_sum_le fun α a => ?_
  rw [mul_right_comm, mul_comm, map_mul, map_prod]
  refine mul_le_mul' ?_ (hd α a)
  have e : ∑ j, α j = t := (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (w816080.w277953 O z j) _)
theorem w467354 {Ω τ : Type} [Field Ω] [Fintype τ] {M δ t : ℕ} {I : Ideal (w387038 M Ω)} {F : Fin (M + 1) → w387038 M Ω}
    {G : Fin (M + 1) → Fin (M + 1) → w387038 M Ω} (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t)
    (c : τ → Ω) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {z : Fin (M + 1) → Ω} (z0 : z ≠ 0) (w730209 : I ≤ w001567 Ω z)
    (O : ValuationSubring Ω) : w874281 O z ^ δ ≤ w874281 O fun p : τ × Fin (M + 1) => c p.1 * v987712 F z p.2 := by
  obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
  obtain ⟨l, w702372⟩ := Function.ne_iff.1 z0
  have v0 : 0 < w874281 O z := (zero_lt_iff.2 ((map_ne_zero _).2 w702372)).trans_le (w816080.w277953 O z l)
  have e1 : z k ^ (t + δ) = ∑ j, aeval z (G k j) * v987712 F z j := by
    have : aeval z _ = 0 := w730209 (hG k).1
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, v987712] using this
  refine le_of_mul_le_mul_left ?_ (pow_pos v0 t)
  rw [← pow_add, show w874281 O z ^ (t + δ) = O.valuation (z k ^ (t + δ)) from (congrArg (· ^ _) e).trans (map_pow _ _ _).symm, e1]
  exact O.valuation.map_sum_le fun j _ => v570682 O ((hG k).2 j) z _ fun α a => let ⟨u, hu⟩ := hc k j α a
    hu ▸ w816080.w277953 O (fun p : τ × Fin (M + 1) => c p.1 * v987712 F z p.2) (u, j)
theorem w656017 (D : v930451 σ) {t : ℕ} {G : Fin (D.M + 1) → Fin (D.M + 1) → w387038 D.M σ.Q}
    (hG : ∀ i, X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t) {τ : Type} [Fintype τ] {c : τ → σ.Q}
    (c0 : c ≠ 0) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {x} (hx : x ∈ D.P) : σ.w868153 x ≤ σ.w868153 c := by
  obtain ⟨z, z0, w730209, hz⟩ := w363654 D hx (fun _ => v818239) fun _ _ z => w148100 z
  obtain ⟨C, hC⟩ := σ.w634901 z (fun p : τ × Fin (D.M + 1) => c p.1 * v987712 D.F z p.2) z0 D.δ 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one]
    exact w467354 hG c hc z0 w730209 O
  have := σ.v277031 (f := fun i => v818239 fun j => σ.rep (x j) i) (g := fun i => v818239 fun j => σ.rep (c j) i) (C := C)
    zero_le_one zero_le_one (by
      filter_upwards [hC, hz, eventually_all.2 fun p : τ × Fin (D.M + 1) => σ.w554532 (c p.1) (v987712 D.F z p.2), σ.w940078 c0,
        σ.w940078 (mt (D.nd z w730209) z0)] with i h1 h2 h3 h4 h5
      rw [funext h3, w839882 h4 h5, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D.δ by exact_mod_cast D.two) (w663510 fun j => σ.rep (z j) i),
        h2.1, h2.2])
  rwa [ofReal_one, one_mul, one_mul] at this

theorem hb : w231710 := fun σ D => by
  obtain ⟨t, G, h⟩ := (w457624 σ D.tov930451).2.2 D.E D.w309973
  exact ⟨_, σ.w171330 (fun u : Σ p : Fin (D.M + 1) × Fin (D.M + 1), (G p.1 p.2).support =>
    (G u.1.1 u.1.2).coeff u.2) fun u => w704711 D (((h _).2 _).2 _), fun x => w656017 D.tov930451 (fun i => ⟨(h i).1, fun j => ((h i).2 j).1⟩)
      (fun e => one_ne_zero (congrFun e none)) fun i j α a => ⟨some ⟨(i, j), α, a⟩, rfl⟩⟩

end
end w740347.w886707
