module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {R Ω : Type} [CommRing R]

private lemma w589322 {a b k l : ℕ} :
    Finsupp.single (0 : Fin 2) k + Finsupp.single 1 l ≤ Finsupp.single 0 a + Finsupp.single 1 b ↔
      k ≤ a ∧ l ≤ b := by
  rw [Finsupp.le_def, Fin.forall_fin_two]
  simp

private lemma w242338 (a b k l : ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b - (Finsupp.single 0 k + Finsupp.single 1 l) =
      Finsupp.single 0 (a - k) + Finsupp.single 1 (b - l) := by
  ext i
  fin_cases i <;> simp

private lemma w618298 (m : Fin 2 →₀ ℕ) :
    Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m := by
  ext i
  fin_cases i <;> simp

private noncomputable def w166659 [CommRing Ω] (κ : R →+* Ω) (c : ℕ → ℕ → R) (x₁ x₂ : Ω)
    (D₁ D₂ : ℕ) : Ω :=
  ∑ a ∈ Finset.range (D₁ + 1), ∑ b ∈ Finset.range (D₂ + 1), κ (c a b) * x₁ ^ a * x₂ ^ b

private lemma w927050 [CommRing Ω] (κ : R →+* Ω) {ι : Type} (t : Finset ι)
    (f : ι → ℕ → ℕ → R) (x₁ x₂ : Ω) (D₁ D₂ : ℕ) :
    w166659 κ (fun a b => ∑ i ∈ t, f i a b) x₁ x₂ D₁ D₂ =
      ∑ i ∈ t, w166659 κ (f i) x₁ x₂ D₁ D₂ := by
  unfold w166659
  simp only [map_sum, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private lemma w871052 [CommRing Ω] (κ : R →+* Ω)
    (H : MvPowerSeries (Fin 2) R) (q : R) (x₁ x₂ : Ω) {k l D₁ D₂ : ℕ} (hk : k ≤ D₁)
    (hl : l ≤ D₂) :
    w166659 κ (fun a b => MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b)
        (MvPowerSeries.monomial (Finsupp.single 0 k + Finsupp.single 1 l) q * H)) x₁ x₂ D₁ D₂ =
      κ q * x₁ ^ k * x₂ ^ l * w166659 κ
        (fun a b => MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) H) x₁ x₂
        (D₁ - k) (D₂ - l) := by
  unfold w166659
  simp only [MvPowerSeries.coeff_monomial_mul, w589322, w242338]
  obtain ⟨E₁, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨E₂, rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [Nat.add_sub_cancel_left]
  rw [show k + E₁ + 1 = k + (E₁ + 1) by omega, Finset.sum_range_add, Finset.mul_sum]
  have h₀ : ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range (l + E₂ + 1),
      κ (if k ≤ a ∧ l ≤ b then q * MvPowerSeries.coeff
        (Finsupp.single 0 (a - k) + Finsupp.single 1 (b - l)) H else 0) * x₁ ^ a * x₂ ^ b = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => ?_
    have : ¬ k ≤ a := by simp at ha; omega
    simp [this]
  rw [h₀, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show l + E₂ + 1 = l + (E₂ + 1) by omega, Finset.sum_range_add, Finset.mul_sum]
  have h₁ : ∑ b ∈ Finset.range l,
      κ (if k ≤ k + a ∧ l ≤ b then q * MvPowerSeries.coeff
        (Finsupp.single 0 (k + a - k) + Finsupp.single 1 (b - l)) H else 0) *
          x₁ ^ (k + a) * x₂ ^ b = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have : ¬ l ≤ b := by simp at hb; omega
    simp [this]
  rw [h₁, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.le_add_right, and_self, ite_true, Nat.add_sub_cancel_left, map_mul, pow_add]
  ring

variable [Field Ω] (ν : AddValuation Ω (WithTop ℝ)) (κ : R →+* Ω)

private lemma w866576 (hκ : ∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) {x₁ x₂ : Ω}
    {l₁ l₂ : ℝ} (hx₁ : ν x₁ = l₁) (hx₂ : ν x₂ = l₂) (z : R) (a b : ℕ) :
    ((((a : ℝ) * l₁ + b * l₂ : ℝ)) : WithTop ℝ) ≤ ν (κ z * x₁ ^ a * x₂ ^ b) := by
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hx₁,
    hx₂, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul, WithTop.coe_add]
  have := add_le_add (add_le_add (hκ z) (le_refl ((((a : ℝ) * l₁ : ℝ)) : WithTop ℝ)))
    (le_refl ((((b : ℝ) * l₂ : ℝ)) : WithTop ℝ))
  rwa [zero_add] at this

private lemma w303045 (hκ : ∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) {x₁ x₂ : Ω}
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx₁ : ν x₁ = l₁) (hx₂ : ν x₂ = l₂)
    (c : ℕ → ℕ → R) (D₁ D₂ : ℕ) : (0 : WithTop ℝ) ≤ ν (w166659 κ c x₁ x₂ D₁ D₂) := by
  refine AddValuation.map_le_sum ν fun a _ => AddValuation.map_le_sum ν fun b _ => ?_
  refine le_trans ?_ (w866576 ν κ hκ hx₁ hx₂ (c a b) a b)
  exact WithTop.coe_nonneg.2 (by positivity)

private lemma w318041 (hκ : ∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) {x₁ x₂ : Ω}
    {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx₁ : ν x₁ = l₁) (hx₂ : ν x₂ = l₂)
    (c : ℕ → ℕ → R) {E D₁ D₂ : ℕ} (h₁ : E ≤ D₁) (h₂ : E ≤ D₂) :
    ((((E : ℝ) + 1) * min l₁ l₂ : ℝ) : WithTop ℝ) ≤
      ν (w166659 κ c x₁ x₂ D₁ D₂ - w166659 κ c x₁ x₂ E E) := by
  unfold w166659
  rw [← Finset.sum_product' (f := fun a b => κ (c a b) * x₁ ^ a * x₂ ^ b),
    ← Finset.sum_product' (f := fun a b => κ (c a b) * x₁ ^ a * x₂ ^ b)]
  have hsub : Finset.range (E + 1) ×ˢ Finset.range (E + 1) ⊆
      Finset.range (D₁ + 1) ×ˢ Finset.range (D₂ + 1) :=
    Finset.product_subset_product (Finset.range_subset_range.2 (by omega))
      (Finset.range_subset_range.2 (by omega))
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine AddValuation.map_le_sum ν fun y hy => ?_
  refine le_trans ?_ (w866576 ν κ hκ hx₁ hx₂ (c y.1 y.2) y.1 y.2)
  refine WithTop.coe_le_coe.2 ?_
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hy
  have hm₁ := min_le_left l₁ l₂
  have hm₂ := min_le_right l₁ l₂
  have hm₀ : 0 < min l₁ l₂ := lt_min hl₁ hl₂
  rcases hy.2 with h | h
  · have h' : (E : ℝ) + 1 ≤ y.1 := by exact_mod_cast h
    nlinarith
  · have h' : (E : ℝ) + 1 ≤ y.2 := by exact_mod_cast h
    nlinarith

private lemma w802398 {ι : Type} (t : Finset ι) (f : ι → Ω) (r : ι → ℝ)
    (h : ∀ i ∈ t, ((r i : ℝ) : WithTop ℝ) ≤ ν (f i)) :
    ((∑ i ∈ t, r i : ℝ) : WithTop ℝ) ≤ ν (∏ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, WithTop.coe_add]
    exact add_le_add (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Helpers

noncomputable def w146322 {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω]
    (κ : w012249 p →+* Ω) (c : ℕ → ℕ → w012249 p) (x₁ x₂ : Ω) (D : ℕ) : Ω :=
  ∑ a ∈ Finset.range (D + 1), ∑ b ∈ Finset.range (D + 1), κ (c a b) * x₁ ^ a * x₂ ^ b

theorem w368387 {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : w012249 p →+* Ω)
    (hκ : ∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) {x₁ x₂ : Ω} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hx₁ : ν x₁ = l₁) (hx₂ : ν x₂ = l₂) (ζ : w012249 p)
    (G : MvPowerSeries (Fin 2) (w012249 p)) (N : ℕ × ZMod p × ℕ → ℕ)
    (s : Finset (ℕ × ZMod p × ℕ)) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D →
      ((∑ z ∈ s, (N z : ℝ) * min (z.1 * l₁) (z.2.2 * l₂) : ℝ) : WithTop ℝ) ≤
      ν (w146322 κ (fun a b => MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b)
        (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
          MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N z)) x₁ x₂ D) := by
  set μ := min l₁ l₂ with hμ
  have hμ0 : 0 < μ := lt_min hl₁ hl₂
  set V : ℝ := ∑ z ∈ s, (N z : ℝ) * min (z.1 * l₁) (z.2.2 * l₂) with hV
  let Q : MvPolynomial (Fin 2) (w012249 p) := ∏ z ∈ s, (MvPolynomial.X 1 ^ z.2.2 -
    MvPolynomial.C (ζ ^ z.2.1.val) * MvPolynomial.X 0 ^ z.1) ^ N z
  have hQ : (Q : MvPowerSeries (Fin 2) (w012249 p)) = ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N z := by
    simp only [Q, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, map_pow, map_sub,
      map_mul]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  have w723079 : (Q : MvPowerSeries (Fin 2) (w012249 p)) =
      ∑ m ∈ Q.support, MvPowerSeries.monomial m (Q.coeff m) := by
    conv_lhs => rw [Q.as_sum]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  have w000881 : MvPolynomial.eval₂ κ ![x₁, x₂] Q =
      ∏ z ∈ s, (x₂ ^ z.2.2 - κ (ζ ^ z.2.1.val) * x₁ ^ z.1) ^ N z := by
    simp [Q, MvPolynomial.eval₂_prod]
  have hQx : ((V : ℝ) : WithTop ℝ) ≤ ν (MvPolynomial.eval₂ κ ![x₁, x₂] Q) := by
    rw [w000881, hV]
    refine w802398 ν s _ _ fun z _ => ?_
    have hb : ((min (z.1 * l₁) (z.2.2 * l₂) : ℝ) : WithTop ℝ) ≤
        ν (x₂ ^ z.2.2 - κ (ζ ^ z.2.1.val) * x₁ ^ z.1) := by
      refine AddValuation.map_le_sub ν ?_ ?_
      · rw [AddValuation.map_pow, hx₂, ← WithTop.coe_nsmul, nsmul_eq_mul]
        exact WithTop.coe_le_coe.2 (min_le_right _ _)
      · rw [AddValuation.map_mul, AddValuation.map_pow, hx₁, ← WithTop.coe_nsmul, nsmul_eq_mul]
        have := add_le_add (hκ (ζ ^ z.2.1.val)) (le_refl (((z.1 : ℝ) * l₁ : ℝ) : WithTop ℝ))
        rw [zero_add] at this
        exact (WithTop.coe_le_coe.2 (min_le_left _ _)).trans this
    calc (((N z : ℝ) * min (z.1 * l₁) (z.2.2 * l₂) : ℝ) : WithTop ℝ)
        = N z • ((min (z.1 * l₁) (z.2.2 * l₂) : ℝ) : WithTop ℝ) := by
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]
      _ ≤ N z • ν (x₂ ^ z.2.2 - κ (ζ ^ z.2.1.val) * x₁ ^ z.1) := nsmul_le_nsmul_right hb (N z)
      _ = ν ((x₂ ^ z.2.2 - κ (ζ ^ z.2.1.val) * x₁ ^ z.1) ^ N z) :=
          (AddValuation.map_pow ν _ (N z)).symm
  set d := Q.support.sup fun m => m 0 ⊔ m 1 with hd
  have hm : ∀ m ∈ Q.support, m 0 ≤ d ∧ m 1 ≤ d := fun m hm' =>
    have h := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 ⊔ m 1) hm'
    ⟨le_sup_left.trans h, le_sup_right.trans h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (V / μ)
  refine ⟨d + n, fun D hD => ?_⟩
  set E := D - d with hE
  set c : ℕ → ℕ → w012249 p :=
    fun a b => MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) G with hc
  have w601425 : V ≤ ((E : ℝ) + 1) * μ := by
    have w425667 : (n : ℝ) ≤ E := by exact_mod_cast (show n ≤ E by omega)
    have := (div_lt_iff₀ hμ0).1 hn
    nlinarith
  change _ ≤ ν (w166659 κ _ x₁ x₂ D D)
  rw [← hQ]
  simp only [w723079, Finset.mul_sum, map_sum]
  rw [w927050]
  have w220495 : ∀ m ∈ Q.support, w166659 κ (fun a b => MvPowerSeries.coeff
      (Finsupp.single 0 a + Finsupp.single 1 b) (G * MvPowerSeries.monomial m (Q.coeff m)))
      x₁ x₂ D D = κ (Q.coeff m) * x₁ ^ (m 0) * x₂ ^ (m 1) *
        w166659 κ c x₁ x₂ (D - m 0) (D - m 1) := by
    intro m hm'
    have := w871052 κ G (Q.coeff m) x₁ x₂ (k := m 0) (l := m 1) (D₁ := D)
      (D₂ := D) (by have := (hm m hm').1; omega) (by have := (hm m hm').2; omega)
    rw [w618298] at this
    simp_rw [mul_comm G]
    exact this
  rw [Finset.sum_congr rfl w220495]
  have hsplit : ∑ m ∈ Q.support, κ (Q.coeff m) * x₁ ^ (m 0) * x₂ ^ (m 1) *
        w166659 κ c x₁ x₂ (D - m 0) (D - m 1) =
      w166659 κ c x₁ x₂ E E * MvPolynomial.eval₂ κ ![x₁, x₂] Q +
        ∑ m ∈ Q.support, κ (Q.coeff m) * x₁ ^ (m 0) * x₂ ^ (m 1) *
          (w166659 κ c x₁ x₂ (D - m 0) (D - m 1) - w166659 κ c x₁ x₂ E E) := by
    rw [MvPolynomial.eval₂_eq', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hsplit]
  refine AddValuation.map_le_add ν ?_ ?_
  · rw [AddValuation.map_mul]
    have := add_le_add (w303045 ν κ hκ hl₁ hl₂ hx₁ hx₂ c E E) hQx
    rwa [zero_add] at this
  · refine AddValuation.map_le_sum ν fun m hm' => ?_
    obtain ⟨hk, hl⟩ := hm m hm'
    have h3 := w318041 ν κ hκ hl₁ hl₂ hx₁ hx₂ c (E := E)
      (D₁ := D - m 0) (D₂ := D - m 1) (by omega) (by omega)
    have h4 := w866576 ν κ hκ hx₁ hx₂ (Q.coeff m) (m 0) (m 1)
    have h5 : (0 : WithTop ℝ) ≤ ((((m 0 : ℕ) : ℝ) * l₁ + ((m 1 : ℕ) : ℝ) * l₂ : ℝ) : WithTop ℝ) :=
      WithTop.coe_nonneg.2 (by positivity)
    rw [AddValuation.map_mul]
    calc ((V : ℝ) : WithTop ℝ) ≤ ((((E : ℝ) + 1) * μ : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.2 w601425
      _ = 0 + ((((E : ℝ) + 1) * μ : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (h5.trans h4) h3

theorem w444369 {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : w012249 p →+* Ω)
    (hκ : ∀ z, (0 : WithTop ℝ) ≤ ν (κ z)) {x₁ x₂ : Ω} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hx₁ : ν x₁ = l₁) (hx₂ : ν x₂ = l₂) (ζ : w012249 p)
    (G : MvPowerSeries (Fin 2) (w012249 p)) (N : ℕ) (s : Finset (ℕ × ZMod p × ℕ))
    (hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂) :
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → (((N : ℝ) * ∑ z ∈ s, (z.1 : ℝ) * l₁ : ℝ) : WithTop ℝ) ≤
      ν (w146322 κ (fun a b => MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b)
        (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
          MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N)) x₁ x₂ D) := by
  obtain ⟨D₀, h⟩ := w368387 ν κ hκ hl₁ hl₂ hx₁ hx₂ ζ G (fun _ => N) s
  refine ⟨D₀, fun D hD => le_trans (le_of_eq ?_) (h D hD)⟩
  rw [Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun z hz => by rw [← hs z hz, min_self])

end w387988
