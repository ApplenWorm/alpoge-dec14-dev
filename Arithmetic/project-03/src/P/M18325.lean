import P.M34677
import P.M73302

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

section Clear
variable {R : Type} [CommRing R]

private def clear (n : ℕ) (d : R) : Polynomial R →ₗ[R] R where
  toFun f := Polynomial.eval d (Polynomial.reflect n f)
  map_add' f g := by rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' a f := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rfl

private theorem w913215 (n : ℕ) (d a : R) (f : Polynomial R) :
    clear n d (Polynomial.C a * f) = a * clear n d f := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem w667837 [IsDomain R] {n : ℕ} {d : R} (hd : d ≠ 0) (h : Polynomial R)
    (hn : (h * (Polynomial.X * Polynomial.C d - 1)).natDegree ≤ n) :
    clear n d (h * (Polynomial.X * Polynomial.C d - 1)) = 0 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have e : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) =
      Polynomial.C d * Polynomial.X ^ 1 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    simp only [map_neg, map_one]
    ring
  have h1 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R).natDegree = 1 := by
    rw [e, pow_one, pow_zero, mul_one]
    exact Polynomial.natDegree_linear hd
  have w713276 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) ≠ 0 := fun h2 => by
    rw [h2, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  rw [Polynomial.natDegree_mul h0 w713276, h1] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Polynomial.eval d (Polynomial.reflect (m + 1) _) = 0
  rw [Polynomial.reflect_mul _ _ (by omega : h.natDegree ≤ m) h1.le, Polynomial.eval_mul, e, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl,
    Polynomial.revAt_le zero_le_one]
  simp

private theorem w978665 (p : ℕ) [Fact p.Prime] (g a : R) :
    eval₂Hom (Int.castRingHom R) ![g, g * a] (D.w183744 p) =
      g ^ p * eval₂Hom (Int.castRingHom R) ![1, a] (D.w183744 p) := by
  have key : ∀ u v : MvPolynomial (Fin 2) ℤ,
      (p : MvPolynomial (Fin 2) ℤ) * eval₂Hom (Int.castRingHom _) ![u, v] (D.w183744 p) =
        u ^ p + v ^ p - (u + v) ^ p := fun u v => by
    simpa using congrArg (eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u, v]) (D.w412942 p)
  have h : eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X 0, X 0 * X 1] (D.w183744 p) =
      X 0 ^ p * eval₂Hom (Int.castRingHom _) ![1, X 1] (D.w183744 p) := by
    refine mul_left_cancel₀ (D.w610471 p _) ?_
    rw [key, mul_left_comm, key, ← mul_one_add, mul_pow, mul_pow]
    ring
  have h' := congrArg (eval₂Hom (Int.castRingHom R) ![g, a]) h
  rw [map_mul, D.w629054, D.w629054] at h'
  simpa using h'
end Clear

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α : Type} {dep : α → ℕ} {ω : α → ℝ} {γ γ' : ℝ}

private theorem w460773 (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w626846 : w271546 p dep K ω γ * w271546 p dep K ω γ' ≤ w271546 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ h _ h' => w294710 h h'

private theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Q := 0) (Submodule.zero_mem (w271546 p dep K ω 0)) 0

omit [Fact p.Prime] in
private theorem w957474 (ω : α → ℝ) (v : v973332 dep) : v957260 p ω (Finsupp.single v 1) = ω v.1.1 * w269440 p v := by
  simp [v957260, Finsupp.weight_single]

private theorem w144635 (v : v973332 dep) : (X v : v129527 K dep) ∈ w548977 p dep K 1 (w269440 p v) :=
  w423200.2 fun a ha => by
    unfold X at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), w957474, Pi.one_apply, one_mul]
end Degrees

namespace v754175
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : v754175 ι κ c p) (K : Type) [Field K]

private def w791520 : Submodule K (w007973 K 2 ι) :=
  Submodule.span K (Set.range fun i => (w418905 p K (S.ρ i)).coeff 0)

private def v088177 (F : Polynomial (Polynomial (w007973 K 2 ι))) (m : v174850 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : w007973 K 2 ι) (w : ℝ),
    F = Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e ∧
    q ∈ S.w791520 K ^ e * w271546 p _ K 1 w ∧
    v957260 p (Sum.elim (1 : ι → ℝ) fun o : Option κ => o.elim 0 fun _ => -(2 * 0 + c * 1)) m = w - c * e / p ∧
    v957260 p (Sum.elim (0 : ι → ℝ) fun o : Option κ => o.elim 1 fun _ => -(2 * 1 + c * 0)) m = (i - 2 * e) / p

private theorem w264568 : S.v088177 K 1 0 :=
  Or.inr ⟨0, 0, 1, 0, by simp, by rw [pow_zero, one_mul]; exact w860551, by simp [v957260], by simp [v957260]⟩

private theorem v088177.mul {F F' m m'} (h : S.v088177 K F m) (h' : S.v088177 K F' m') : S.v088177 K (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, w, rfl, hq, h1, h2⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', w', rfl, hq', w860464, h2'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w + w', ?_, ?_, ?_, ?_⟩
  · simp only [pow_add, map_mul]
    ring
  · have := Submodule.mul_mem_mul hq hq'
    rw [mul_mul_mul_comm, ← pow_add] at this
    exact mul_le_mul' le_rfl w626846 this
  · rw [w763942, h1, w860464]
    push_cast
    ring
  · rw [w763942, h2, h2']
    push_cast
    ring

private theorem w046568 (v : v973332 fun _ : ι ⊕ Option κ => 2) :
    S.v088177 K (ev K _ (S.w467127 K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, w269440 p v, ?_, ?_, ?_, ?_⟩
    · simp [w467127, w317477, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · rw [pow_zero, one_mul]
      exact w606670.2 fun a ha => (w423200.1 (w144635 (dep := fun _ : ι => 2) ⟨(l, v.1.2), hj⟩) a ha).le
    · simp [w957474, hl]
    · simp [w957474, hl]
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, 0, ?_, by rw [pow_zero, one_mul]; exact w860551, ?_, ?_⟩
      · simp [w467127, WittVector.teichmuller_coeff_zero]
      · simp [w957474, hl]
      · simp only [w957474, w269440, hl, hj']
        field_simp
        simp
    · refine Or.inl ?_
      simp only [w467127]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (w418905 p K (S.ρ b)).coeff 0, 0, ?_, ?_, ?_, ?_⟩
      · simp only [w467127, WittVector.teichmuller_coeff_zero, pow_zero, pow_one, mul_one]
        ring
      · rw [pow_one, ← mul_one ((w418905 p K (S.ρ b)).coeff 0)]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) w860551
      · simp only [w957474, w269440, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
      · simp only [w957474, w269440, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
    · refine Or.inl ?_
      simp only [w467127]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem w891015 (m : v174850 fun _ : ι ⊕ Option κ => 2) :
    S.v088177 K (ev K _ (S.w467127 K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using w264568 S K
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul S K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using w264568 S K
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul S K (w046568 S K v)

private theorem w307439 [CharP K p] (facts : w856342) (weight : w392683) {b : ℝ} {A : w007973 K 2 ι}
    (hA : A ∈ w271546 p _ K 1 b) {j : ℕ} (hj : j < p) :
    ((ev K _ (S.w467127 K) (S.shift K A)).coeff j).natDegree ≤ 2 * p ∧
      clear (2 * p) ((w418905 p K S.Δ).coeff 0) ((ev K _ (S.w467127 K) (S.shift K A)).coeff j) ∈
        S.w791520 K ^ j * w271546 p _ K 1 (b + 3 * c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hΔ := ((facts p K ι S.Δ).1 c 1 1 S.w965315 zero_le_one fun _ => le_rfl).1
  have h₁ := weight ι κ c p S K 1 1 0 b zero_le_one le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) A hA
  have h₂ := weight ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (w606670.2 fun a _ => by simp [v957260, Finsupp.weight_apply])
  rw [← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Finset.sum_induction _ (fun F : Polynomial (Polynomial (w007973 K 2 ι)) => (F.coeff j).natDegree ≤ 2 * p ∧
    clear (2 * p) ((w418905 p K S.Δ).coeff 0) (F.coeff j) ∈ S.w791520 K ^ j * w271546 p _ K 1 (b + 3 * c))
    (fun F F' h h' => ?_) (by simp) fun m hm => ?_
  · rw [Polynomial.coeff_add, map_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.1 h'.1), add_mem h.2 h'.2⟩
  have hm₁ := w606670.1 h₁ m hm
  have hm₂ := w606670.1 h₂ m hm
  have w295639 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [w295639, map_smul, Polynomial.coeff_smul, LinearMap.map_smul_of_tower]
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    rcases w891015 S K m with h | ⟨e, i, q, w, h, hq, h1, h2⟩ <;> rw [h]
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with w862095
    · rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * e := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * e := by exact_mod_cast this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with w862095
    · subst w862095
      rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * j := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * j := by exact_mod_cast this
      change Polynomial.eval _ (Polynomial.reflect _ _) ∈ _
      rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h4 := Submodule.mul_mem_mul hq (w539713 hΔ (2 * p - i))
      rw [mul_assoc] at h4
      refine mul_le_mul' le_rfl (w626846.trans (w460773 ?_)) h4
      have h5 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
      have w911673 : ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * c :=
        calc ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * p * (c * 1 / p) := by gcongr
          _ = 2 * c := by field_simp
      have h7 : (c : ℝ) * j / p ≤ c := by
        rw [div_le_iff₀ hp]
        gcongr
      have w376869 : w - c * j / p ≤ b := h1 ▸ hm₁
      exact (add_le_add (sub_le_iff_le_add.1 w376869) w911673).trans (by linarith only [h7])
    · simp

private theorem w687000 (e : ℕ) : S.w791520 K ^ e ≤ (w548977 p (fun _ : κ => 2) K 1 (e / p)).map
    (ev K (fun _ : κ => 2) fun i => w418905 p K (S.ρ i)).toLinearMap := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction e with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h1 := w595802 (Q := 0) (Submodule.zero_mem (w548977 p (fun _ : κ => 2) K 1 (p : ℝ)⁻¹)) 0
    rw [pow_zero, ← div_eq_mul_inv] at h1
    exact ⟨1, h1, map_one (ev K (fun _ : κ => 2) fun i => w418905 p K (S.ρ i))⟩
  | succ e ih =>
    have h1 : S.w791520 K ≤ (w548977 p (fun _ : κ => 2) K 1 (1 / p)).map
        (ev K (fun _ : κ => 2) fun i => w418905 p K (S.ρ i)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h2 := w144635 (p := p) (K := K) (dep := fun _ : κ => 2) ⟨(i, 0), Nat.two_pos⟩
      have h3 : w269440 (dep := fun _ : κ => 2) p ⟨(i, 0), Nat.two_pos⟩ = 1 / p := by
        change (p : ℝ) ^ 1 / (p : ℝ) ^ 2 = 1 / p
        field_simp
      rw [h3] at h2
      exact ⟨_, h2, aeval_X _ _⟩
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x', hx', rfl⟩ := ih hx
    obtain ⟨y', hy', rfl⟩ := h1 hy
    have h4 := w256183 hx' hy'
    rw [← add_div, ← Nat.cast_succ] at h4
    exact ⟨x' * y', h4, map_mul (ev K (fun _ : κ => 2) fun i => w418905 p K (S.ρ i)) _ _⟩

private theorem w018455 (f : MvPolynomial ι ℤ) : aeval (S.w467127 K) (rename Sum.inl f) =
    WittVector.map (Polynomial.C.comp Polynomial.C) (w418905 p K f) := by
  unfold w418905
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    simp only [map_mul, hf, rename_X, aeval_X]
    rfl

variable [CharP K p] (facts : w856342)
include facts

private theorem w188649 (i : κ) : ev K _ (S.w467127 K)
    ((w418905 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0) =
      Polynomial.X * Polynomial.C (Polynomial.C ((w418905 p K (S.ρ i)).coeff 0)) := by
  rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, aeval_X]
  simp only [w467127, WittVector.teichmuller_coeff_zero]

private theorem w941728 (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < 2) : ev K _ (S.w467127 K)
    ((w418905 (ι := ι ⊕ Option κ) p K (rename .inl f)).coeff j) =
      Polynomial.C (Polynomial.C ((w418905 p K f).coeff j)) := by
  rw [(facts p K _ _).2.2 _ _ j hj, w018455, WittVector.map_coeff, RingHom.comp_apply]

private theorem w521102 {H : w007973 K 2 (ι ⊕ Option κ)} (hH : H ∈ S.w090194 K) :
    ∃ a b, ev K _ (S.w467127 K) H = a * Polynomial.X ^ p +
      b * Polynomial.C (Polynomial.X * Polynomial.C ((w418905 p K S.Δ).coeff 0) - 1) := by
  have w573381 : ev K _ (S.w467127 K)
      ((w418905 (ι := ι ⊕ Option κ) p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0) =
        Polynomial.C (Polynomial.X * Polynomial.C ((w418905 p K S.Δ).coeff 0) - 1) := by
    rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, map_sub, map_mul, map_one, aeval_X, w018455,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, map_one]
    simp only [w467127, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, WittVector.map_coeff,
      RingHom.comp_apply, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  have hle : Ideal.map (ev K (fun _ : ι ⊕ Option κ => 2) (S.w467127 K)).toRingHom (S.w090194 K) ≤
      Ideal.span {Polynomial.X ^ p} ⊔
        Ideal.span {Polynomial.C (Polynomial.X * Polynomial.C ((w418905 p K S.Δ).coeff 0) - 1)} := by
    rw [w090194, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, ← Ideal.span_singleton_pow]
    refine sup_le_sup (Ideal.pow_right_mono (Ideal.span_le.2 ?_) p) (Ideal.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := Ideal.mul_mem_right (Polynomial.C (Polynomial.C ((w418905 p K (S.ρ i)).coeff 0))) _
        (Ideal.mem_span_singleton_self Polynomial.X)
      rw [← w188649 S K facts i] at h1
      exact h1
    · rintro _ ⟨_, rfl, rfl⟩
      exact Ideal.subset_span w573381
  obtain ⟨u, hu, v, hv', h⟩ := Submodule.mem_sup.1 (hle (Ideal.mem_map_of_mem _ hH))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv'
  exact ⟨a, b, h.symm⟩

private theorem w603887 (weight : w392683) (h₀ : (w418905 p K S.Δ).coeff 0 ≠ 0) {b b' : ℝ}
    {G B : w007973 K 2 ι} (hG : G ∈ w271546 p _ K 1 b') (hB : B ∈ w271546 p _ K 1 b) {g : w007973 K 2 (ι ⊕ Option κ)}
    (hg : S.shift K G - g ∈ S.w090194 K) {γ : Polynomial (w007973 K 2 ι)}
    (hγ : ev K _ (S.w467127 K) g = γ.map Polynomial.C) :
    S.v209279 K (G * B) = ∑ j ∈ Finset.range p, clear (2 * p) ((w418905 p K S.Δ).coeff 0)
      ((γ.map Polynomial.C * ev K _ (S.w467127 K) (S.shift K B)).coeff j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a, a', h⟩ := w521102 S K facts (Ideal.mul_mem_right (S.shift K B) _ hg)
  rw [sub_mul, ← map_mul (S.shift K), map_sub, map_mul _ g, hγ] at h
  have hc := congrArg (fun F => Polynomial.coeff F j) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj'),
    Polynomial.coeff_mul_C, zero_add] at hc
  have h1 := (w307439 S K facts weight (w294710 hG hB) hj').1
  have h2 : ((γ.map Polynomial.C * ev K _ (S.w467127 K) (S.shift K B)).coeff j).natDegree ≤ 2 * p := by
    rw [Polynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (w307439 S K facts weight hB (by omega)).1
  have h3 := w667837 (n := 2 * p) h₀ (a'.coeff j)
    (by rw [← hc]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))
  rw [← hc, map_sub] at h3
  exact sub_eq_zero.1 h3

private theorem w775811 (j : ℕ) : S.w791520 K ^ j ≤ w271546 p _ K 1 (j * (c * 1 / p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le, Nat.cast_zero, zero_mul]
    exact w860551
  | succ j ih =>
    have h1 : S.w791520 K ≤ w271546 p _ K 1 (c * 1 / p) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ((facts p K ι (S.ρ i)).1 c 1 1 (S.w502997 i) zero_le_one fun _ => le_rfl).1)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h1).trans w626846
end v754175

private theorem w638889 {R : Type} [CommRing R] (F : Polynomial R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (F - Polynomial.X * F).coeff j = F.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

open v754175 in
theorem w351393 : w455648 := by
  intro facts weight relations w546284 _ ι κ _ _ c p _ S K _ _ _ h₀ b A hA
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have w532567 : ∀ {w : ℝ}, w = 1 → (w548977 p (fun _ : κ => 2) K 1 w).map
      (ev K (fun _ : κ => 2) fun i => w418905 p K (S.ρ i)).toLinearMap ≤
        w783971 p K 2 (b + (9 * c + 2)) fun i => w418905 p K (S.ρ i) := by
    rintro _ rfl
    refine Submodule.map_mono fun Q hQ => ⟨w910113.2 fun a ha => (w423200.1 hQ a ha).ge,
      w606670.2 fun a ha => (w423200.1 hQ a ha).le.trans ?_⟩
    push_cast
    linarith
  have w512847 := (w687000 S K p).trans (w532567 (div_self hp.ne'))
  let 𝒯 := (w546284 ι κ c p S K).1.mk' _
  change A ∈ (w175660 p K S.ρ (b + (9 * c + 2))).comap 𝒯
  refine (?_ : w298735 p K S.ρ b ≤ _) hA
  rw [w298735, ← Submodule.span_eq (w271546 p _ K 1 b), Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, hj, rfl⟩, B, hB, rfl⟩
  change S.v209279 K (_ * B) ∈ w175660 p K S.ρ (b + (9 * c + 2))
  have hG := (facts p K ι (S.ρ i)).1 c 1 1 (S.w502997 i) zero_le_one fun _ => le_rfl
  have h0 : (w418905 p K (S.ρ i)).coeff 0 ∈ S.w791520 K := Submodule.subset_span ⟨i, rfl⟩
  have hrel := relations ι κ c p S K i j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [w603887 S K facts weight h₀ hG.1 hB hrel
      (γ := Polynomial.C ((w418905 p K (S.ρ i)).coeff 0) * (1 - Polynomial.X)) (by
        rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, map_add, map_neg, w188649 S K facts,
          w941728 S K facts _ hj]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X]
        ring)]
    have w033192 := w638889 (ev K _ (S.w467127 K) (S.shift K B)) (p - 1)
    rw [Nat.sub_add_cancel hp1] at w033192
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X,
      mul_assoc, sub_mul, one_mul, Polynomial.coeff_C_mul, w913215]
    rw [← Finset.mul_sum, ← map_sum (clear _ _), w033192]
    have h1 := Submodule.mul_mem_mul h0 (w307439 S K facts weight hB (Nat.sub_lt hp1 one_pos)).2
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1] at h1
    refine mul_le_mul' w512847 (w460773 ?_) h1
    push_cast
    linarith
  · have h1 : (w418905 p K (S.ρ i)).coeff 1 ∈
        w783971 p K 2 (b + (9 * c + 2)) fun i => w418905 p K (S.ρ i) :=
      w532567 (w := w269440 (dep := fun _ : κ => 2) p ⟨(i, 1), hj⟩) (div_self (pow_pos hp 2).ne')
        ⟨X ⟨(i, 1), hj⟩, w144635 _, aeval_X _ _⟩
    rw [w603887 S K facts weight h₀ hG.2 hB hrel
      (γ := Polynomial.C ((w418905 p K (S.ρ i)).coeff 1) + Polynomial.C ((w418905 p K (S.ρ i)).coeff 0 ^ p) *
        (eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, -Polynomial.X] (D.w183744 p)).map (Int.castRingHom _)) (by
        rw [D.w059716, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos _ _ _ one_pos,
          add_zero, map_add, w941728 S K facts _ hj, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_map, ← Polynomial.coe_mapRingHom, D.w629054]
        congr 1
        refine (D.w629054 (ev K (fun _ : ι ⊕ Option κ => 2) (S.w467127 K)).toRingHom _ _ _).trans ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_pow, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_neg, Polynomial.map_one]
        rw [w188649 S K facts, w941728 S K facts _ Nat.two_pos, ← w978665, mul_neg, mul_comm Polynomial.X])]
    refine Submodule.sum_mem _ fun j hj' => ?_
    rw [Polynomial.coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x.2 < p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have := Finset.mem_range.1 hj'
      omega
    rw [Polynomial.coeff_map, w913215]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm (_ ^ p),
        ← zsmul_eq_mul,
        Polynomial.coeff_C]
      refine add_mem ?_ (zsmul_mem (w512847 (Submodule.pow_mem_pow _ h0 p)) _)
      split_ifs
      exacts [h1, zero_mem _]
    · refine ((mul_le_mul' (w775811 S K facts _) le_rfl).trans (w626846.trans (w460773 ?_)))
        (w307439 S K facts weight hB hx').2
      have h5 : (x.2 : ℝ) * (c * 1 / p) ≤ c :=
        calc (x.2 : ℝ) * (c * 1 / p) ≤ p * (c * 1 / p) := by gcongr
          _ = c := by field_simp
      push_cast
      linarith

end w439130.w250134.w618655
