module
public import P.M33885

@[expose] public section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w675983 {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (P : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f P z = eval₂ i (fun c => f c z) P := by
  have h := map_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f
    (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [hc] at h
  exact h

private theorem w619381 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔ ∀ z, eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  unfold w798904
  rw [RingHom.mem_ker]
  constructor
  · intro h z
    have hz := congrFun h z
    rw [w675983] at hz
    exact hz
  · intro h
    funext z
    rw [w675983]
    exact h z

private theorem w770020 {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F} (hρ : w099430 L i τ M F ρ)
    (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ)
    (hz : eval₂ i (fun c => w304546 M τ z c) P ≠ 0) : ρ P ≠ 0 := by
  intro h
  have hmem : P ∈ RingHom.ker ρ := RingHom.mem_ker.mpr h
  rw [hρ, w619381] at hmem
  exact hz (hmem z)

private theorem w830451 {L : Type} [Field L] (i : L →+* ℂ)
    (y : w935068 g M → L) (v : w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L) :
    eval₂ i v (w372678 y P) = eval₂ i (Sum.elim (i ∘ y) v) P := by
  unfold w372678
  rw [aeval_eq_bind₁, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext c
  cases c <;> simp

private theorem w619011 {σ τ L : Type} [CommSemiring L] (i : L →+* ℂ) (κ : ℂ)
    (u : σ → ℂ) (v : τ → ℂ) (P : MvPolynomial (σ ⊕ τ) L) (d : ℕ)
    (hP : P.IsWeightedHomogeneous (Sum.elim (fun _ => 1) fun _ => 0) d) :
    eval₂ i (Sum.elim (κ • u) v) P = κ ^ d * eval₂ i (Sum.elim u v) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [eval₂_monomial, eval₂_monomial, Finsupp.prod, Finsupp.prod]
  have key : ∀ x, Sum.elim (κ • u) v x ^ m x =
      κ ^ (m x * Sum.elim (fun _ => 1) (fun _ => 0) x) * Sum.elim u v x ^ m x := by
    intro x
    cases x with
    | inl a => simp [mul_pow]
    | inr b => simp
  rw [Finset.prod_congr rfl fun x _ => key x, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ m.support, m x * Sum.elim (fun _ => 1) (fun _ => 0) x = d := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  rw [hsum]
  ring

private theorem w504000 {L : Type} [Field L] (y : w935068 g M → L)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L) (e : ℕ)
    (hP : P.IsWeightedHomogeneous (w101779 g M) e) :
    (w372678 y P).IsHomogeneous e := by
  classical
  unfold w372678
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, Finsupp.prod]
  have w728137 : (∏ x ∈ m.support, (Sum.elim (fun c => C (y c)) X x :
      MvPolynomial (w935068 g M) L) ^ m x).IsHomogeneous
        (∑ x ∈ m.support, w101779 g M x * m x) := by
    refine IsHomogeneous.prod _ _ _ fun x _ => ?_
    cases x with
    | inl c => simpa [w101779] using (isHomogeneous_C _ (y c)).pow (m (Sum.inl c))
    | inr c => simpa [w101779] using (isHomogeneous_X L c).pow (m (Sum.inr c))
  have hsum : ∑ x ∈ m.support, w101779 g M x * m x = e := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul, mul_comm]
  rw [hsum] at w728137
  simpa [algebraMap_eq] using w728137.C_mul (P.coeff m)

private theorem w303945 {σ L : Type} [Field L] (i : L →+* ℂ) (A : MvPolynomial σ ℂ)
    (hA : ∀ m, A.coeff m ∈ i.range) : ∃ A' : MvPolynomial σ L, A'.map i = A := by
  classical
  have h : A ∈ Set.range (MvPolynomial.map i) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp ha
    exact RingHom.mem_range.mp (hA m)
  exact h

private theorem w252035 {σ L : Type} [Field L] (i : L →+* ℂ) {w : σ → ℕ}
    {n : ℕ} {P : MvPolynomial σ L} (h : (P.map i).IsWeightedHomogeneous w n) :
    P.IsWeightedHomogeneous w n := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero i).mpr hm

private theorem w448110 {T : Finset (w935068 g M)}
    (τ : Matrix (Fin g) (Fin g) ℂ) (hT : w699993 M T)
    (h : eval (w453003 M τ) (w787330 T) ≠ 0) : ∃ c, w667951 M τ c ≠ 0 := by
  have h0 : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨Nat.zero_lt_two, Nat.zero_lt_two⟩
  obtain ⟨c, hc, -⟩ := hT.2.2.2 h0
  refine ⟨c, ?_⟩
  simp only [w787330, map_prod, eval_X] at h
  exact (Finset.prod_ne_zero_iff.mp h) c hc

theorem w164651 : w506947 := by
  intro w169809 w600426 hMod w115381 w703352 w654203 w449987 w753572 hcyc w855606 w781847 w613870 _ g
  obtain ⟨M₁, hM₁, w086366⟩ := w169809 g
  obtain ⟨M₂, hM₂, w107797⟩ := w654203 g
  obtain ⟨M₃, w188905, w494398⟩ := w781847 g
  refine ⟨M₁ * M₂ * M₃ * 4, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₁ hM₂) w188905) (by norm_num),
    fun M hM hdvd => ?_⟩
  have h1 : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃ * 4, by ring⟩ hdvd
  have h2 : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃ * 4, by ring⟩ hdvd
  have h3 : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * 4, by ring⟩ hdvd
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂ * M₃, by ring⟩ hdvd
  intro τ hτ L _ _ i y hy hζ F _ _ ρ hρ
  obtain ⟨I, hI⟩ := w494398 M hM h3 τ hτ 0
  obtain ⟨T, hT, w172530⟩ := w613870 g M hM h4 τ hτ
  obtain ⟨b, hb⟩ := w448110 τ hT w172530
  obtain ⟨A, B, d, e, hAK, hBK, hA, hB, w759487, z₁, w670538, w937041⟩ := w086366 M hM h1 τ hτ I b hb ⟨0, hI⟩
  have hrhs : (2 * Real.pi * Complex.I) ^ g * eval (w200916 M τ z₁) A *
      w667951 M τ b ^ 2 * w304546 M τ z₁ (I none) ^ (g + 1) ≠ 0 := by
    rw [← w759487 τ hτ z₁]
    exact mul_ne_zero w670538 w937041
  have w279884 : eval (w200916 M τ z₁) A ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  have hc₀ : w304546 M τ z₁ (I none) ≠ 0 := by
    intro h
    apply hrhs
    rw [h]
    simp
  obtain ⟨⟨ζ', hζ'⟩, -⟩ := hcyc M hM L i i hζ
  obtain ⟨w245618, rfl⟩ := w303945 i A fun m => w753572 M L i ζ' hζ' _ (hAK m)
  obtain ⟨w384032, rfl⟩ := w303945 i B fun m => w753572 M L i ζ' hζ' _ (hBK m)
  have w748681 : w002600 w245618 d e :=
    ⟨w252035 i hA.1, w252035 i hA.2⟩
  have w482950 : w002600 w384032 d e :=
    ⟨w252035 i hB.1, w252035 i hB.2⟩
  obtain ⟨w568087, w546330⟩ := hy
  have hsub : ∀ (z : Fin g → ℂ) (P : MvPolynomial (w935068 g M ⊕ w935068 g M) L),
      P.IsWeightedHomogeneous (w906431 g M) d →
      eval (w200916 M τ z) (P.map i) =
        w568087 ^ d * eval₂ i (fun c => w304546 M τ z c) (w372678 y P) := by
    intro z P hP
    rw [eval_map, w830451, ← w619011 i w568087 _ _ P d hP]
    unfold w200916
    rw [w546330]
  have w574023 : ρ (w372678 y w245618) ≠ 0 := by
    refine w770020 hρ _ z₁ fun h => w279884 ?_
    rw [hsub z₁ w245618 w748681.1, h, mul_zero]
  have w759598 : ρ (w372678 y w384032) ≠ 0 := by
    refine w770020 hρ _ z₁ fun h => w670538 ?_
    rw [hsub z₁ w384032 w482950.1, h, mul_zero]
  have w374526 : ρ (X (I none)) ≠ 0 :=
    w770020 hρ _ z₁ (by rwa [eval₂_X])
  obtain ⟨z₀, hz₀⟩ := w449987 g M τ hM hτ (w450659 hM)
  have w401770 : ρ (X (w450659 hM)) ≠ 0 :=
    w770020 hρ _ z₀ (by rwa [eval₂_X])
  have hyb : y b ≠ 0 := by
    intro h
    apply hb
    rw [w546330]
    simp [h]
  have hgen := w107797 M hM h2 τ hτ L i y ⟨w568087, w546330⟩ hζ
  obtain ⟨x, hx, w254762⟩ := w703352 g M hM τ hτ L i F ρ hρ w401770 hgen I ⟨z₁, w937041⟩
  obtain ⟨m₀, w171211, hmf⟩ := hMod g M hM L y F ρ b (w372678 y w245618)
    (w372678 y w384032) e x (w504000 y w245618 e w748681.2)
    (w504000 y w384032 e w482950.2) w574023 w759598 hyb w401770 w254762
  refine ⟨m₀, fun s k hk w099518 σ hσ τ' κ hτ' w441061 w532567 => ?_⟩
  obtain ⟨φ, hφ⟩ := w855606 L i s
  have w398641 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  have w335495 : φ (w281611 M 1) = w281611 M k := by
    rw [← hζ', hφ, w099518 ζ' hζ']
  have w895881 := w600426 g M hM φ k hk w335495 σ hσ I b (w245618.map i) (w384032.map i) hAK hBK w759487 τ' hτ'
  simp only [map_map, w398641] at w895881
  have hε : ∀ c : w935068 g M, w566588 M k c ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hκ : κ ≠ 0 := by
    obtain ⟨T', hT', w083698⟩ := w613870 g M hM h4 τ' hτ'
    obtain ⟨c', hc'⟩ := w448110 τ' hT' w083698
    intro h
    have hc := congrFun w532567 (σ.symm c')
    simp only [h, zero_smul, Pi.zero_apply, Equiv.apply_symm_apply] at hc
    exact mul_ne_zero (hε _) hc' hc
  exact w115381 g M hM L y F ρ m₀ I b w245618 w384032 d e s τ' σ (w566588 M k) κ w748681 w482950 hyb hκ w574023 w374526
    (fun j => by rw [w171211 j]; exact hx j) hmf hτ' hε w441061 w532567 w895881

end w439130.w611278
