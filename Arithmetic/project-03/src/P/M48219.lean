import P.M57609

open MvPolynomial

namespace w439130.w873140

open w357961.w560388.w846893
open w357961.w560388.w779380 (w646443)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem w951422 {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : v973332 dep) :
    1 / (p : ℝ) ^ n ≤ w269440 p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [w269440]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem w063469 {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : v174850 dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ v957260 p 1 a := by
  obtain ⟨v, w573381⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : v957260 p 1 a = ∑ u ∈ a.support, (a u : ℝ) * w269440 p u := by
    simp [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero w573381)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ w269440 p v := w951422 hn v
    _ ≤ (a v : ℝ) * w269440 p v := le_mul_of_one_le_left (w267481 v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * w269440 p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * w269440 p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (w267481 u).le) (Finsupp.mem_support_iff.2 w573381)

variable {K : Type} [Field K]

private theorem w333120 [Finite ι] (y : w300491 p ι K) {Q : v129527 K dep} {γ : ℝ}
    (h : Q ∈ w271546 p dep K 1 γ) : v159054 dep K y Q ∈ w271546 p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine w606670.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ w240864 p dep K 1 (γ + ε) :=
    w516864.2 fun b hb => (w606670.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact w516864.1 (w987774 (fun _ => zero_le_one) y hQ) a ha

private theorem w294515 (y : w300491 p ι K) (Q : v129527 K dep) : v159054 dep K y (v159054 dep K (-y) Q) = Q := by
  rw [← w150186, add_neg_cancel, w540329, AlgHom.id_apply]

private theorem w302312 {Q : v129527 K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ w360719 p dep K 1 γ) : Q ∈ w518310 p dep K 1 θ :=
  w230301.2 fun a ha => hθ.trans_le (w910113.1 h a ha)

private theorem w772503 (Q : v129527 K dep) : Q ∈ w360719 p dep K 1 0 :=
  w910113.2 fun a _ => w073840 (fun _ => zero_le_one) a

theorem w965133 : w895858 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have w313712 : w502878 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [w502878]
  rw [w313712]
  generalize w664217 p (w646443 p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = v159054 dep (w646443 p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = v159054 dep (w646443 p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (w646443 p) dep y F := by
    rw [hF', constantCoeff_eq, w047974, w379477, Module.End.one_apply]
  generalize ev (w646443 p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : v129527 (w646443 p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := w930953 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have w971281 : u ∈ w360719 p dep (w646443 p) 1 δ := w910113.2 fun a ha => w930953 ▸ w063469 hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨w630828, w285364⟩ : ∃ w630828 : v129527 (w646443 p) dep, w630828 = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : v129527 (w646443 p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have w594631 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * w630828 = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * w594631 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * w285364
  obtain ⟨H', w155154⟩ : ∃ H' : v129527 (w646443 p) dep,
      H' = ∑ a ∈ w630828.support.filter (fun a => v957260 p 1 a ≤ x), monomial a (w630828.coeff a) := ⟨_, rfl⟩
  obtain ⟨w433116, w858751⟩ : ∃ w433116 : v129527 (w646443 p) dep,
      w433116 = ∑ a ∈ w630828.support.filter (fun a => ¬v957260 p 1 a ≤ x), monomial a (w630828.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : w630828 = H' + w433116 := by
    rw [w155154, w858751, Finset.sum_filter_add_sum_filter_not]
    exact w630828.as_sum
  have w837062 : H' ∈ w271546 p dep (w646443 p) 1 x := w155154 ▸ Submodule.sum_mem _ fun a ha =>
    w606670.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have w220781 : w433116 ∈ w518310 p dep (w646443 p) 1 x := w858751 ▸ Submodule.sum_mem _ fun a ha =>
    w230301.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + w433116 * F' := by
    linear_combination (-1 : v129527 (w646443 p) dep) * key + F' * hsplit
  refine ⟨v159054 dep (w646443 p) (-y) H', w333120 (-y) w837062, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, w294515, ← hF', ← hG', e]
  refine Submodule.add_mem _ (w302312 (hxk.trans_eq (add_zero _).symm)
    (w262550 (w034142 w971281 k) (w772503 G'))) ?_
  simpa using w545178 w220781 (w772503 F')

end w439130.w873140
