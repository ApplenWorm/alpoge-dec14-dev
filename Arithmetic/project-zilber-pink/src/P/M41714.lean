module
public import P.M39175

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private lemma w104209 {A B σ : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (f : σ → A)
    (p : MvPolynomial σ ℤ) : φ (aeval f p) = aeval (φ ∘ f) p := by
  simp only [aeval_def, hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

private lemma w478606 {A σ : Type*} [CommRing A] (w : σ → ℕ) (f : σ → A) (t : A)
    {m : ℕ} (p : MvPolynomial σ ℤ) (hp : p.IsWeightedHomogeneous w m) :
    aeval (fun v => t ^ w v * f v) p = t ^ m * aeval f p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hp (mem_support_iff.mp hd)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [← hw, Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul, mul_comm (w _)]
  ring

private lemma w907682 {A ι κ : Type*} [CommRing A] {n G : ℕ}
    (d : Fin n → MvPolynomial (ι ⊕ κ) ℤ)
    (hd : ∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1)) ((j + 1) * G))
    (u : ι → A) (v : κ → A) (t V : A) :
    (V * t ^ G) ^ n + ∑ j : Fin n, aeval (Sum.elim u fun c => v c * t) (d j) *
        (V * t ^ G) ^ (n - 1 - (j : ℕ)) =
      t ^ (G * n) * (V ^ n + ∑ j : Fin n, aeval (Sum.elim u v) (d j) * V ^ (n - 1 - (j : ℕ))) := by
  have hsub : (Sum.elim u fun c => v c * t) = fun s =>
      t ^ (Sum.elim (fun _ => 0) (fun _ => 1) s : ℕ) * Sum.elim u v s := by
    funext s
    cases s <;> simp [mul_comm]
  rw [hsub, mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← pow_mul, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [w478606 _ _ _ _ (hd j), mul_pow, ← pow_mul]
    have hj : (j + 1 : ℕ) + (n - 1 - j) = n := by omega
    have : G * n = (j + 1) * G + G * (n - 1 - j) := by
      conv_lhs => rw [← hj]
      ring
    rw [this, pow_add]
    ring

private lemma w208665 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : ℕ} (c : Fin n → R) (w : A)
    (h : w ^ n + ∑ j : Fin n, algebraMap R A (c j) * w ^ (n - 1 - (j : ℕ)) = 0) :
    IsIntegral R w := by
  classical
  refine ⟨Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (n - 1 - (j : ℕ)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rcases n with _ | n
    · simp
    · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (by omega : n + 1 - 1 - (j : ℕ) < n + 1)
  · simpa [Polynomial.eval₂_finsetSum] using h

theorem w481476 : w406968 := by
  intro hq w354342 w706694 hbase hinj w372025 hrw hχ g M hM N₁ h4 hU τ hτ L _ _ i y κ hκ _ F _ _ ρ hρ m₀
    w912463 L' _ _ _ K' _ _ _ _ _ _ b a β hyb hx0 w365541 hdu
  classical
  have hθ : ∀ c, w667951 M τ c = κ * i (y c) := fun c => by
    simpa using congrFun hκ c
  have w336326 : κ ≠ 0 := by
    rintro rfl
    obtain ⟨T, hT, w713276⟩ := hχ g M hM h4 τ hτ
    obtain ⟨c, w251034, -⟩ := hT.2.surjOn (show ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    apply w713276
    simp only [w787330, map_prod, eval_X, w453003]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp w251034) (by simp [hθ])
  have w055743 : w667951 M τ b ≠ 0 := by
    rw [hθ]
    exact mul_ne_zero w336326 ((map_ne_zero i).mpr hyb)
  have key : ∀ e : Fin (g + 1) → w935068 g M, ∃ V : w508860 hM ρ,
      w439020 L (fun j => w944897 hM ρ (e j)) =
        (V * algebraMap L (w508860 hM ρ) (y b ^ 2)) • m₀.w876779 L _ ∧
      ∃ (n : ℕ) (d : Fin n → MvPolynomial (w935068 g M ⊕ w935068 g M) ℤ),
        (∀ j, (d j).IsWeightedHomogeneous (Sum.elim (fun _ => 0) (fun _ => 1))
          ((j + 1) * (g + 1))) ∧
        ((N₁ : w508860 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (w508860 hM ρ) (y c / y b))
            (w944897 hM ρ)) (d j) * ((N₁ : w508860 hM ρ) * V) ^ (n - 1 - (j : ℕ))
          = 0 := by
    intro e
    obtain ⟨c, hc⟩ := w706694 g L (w508860 hM ρ) m₀
      (w439020 L fun j => w944897 hM ρ (e j))
    have hA : algebraMap L (w508860 hM ρ) (y b ^ 2) ≠ 0 :=
      (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
    obtain ⟨V, w093242⟩ : ∃ V, V * algebraMap L (w508860 hM ρ) (y b ^ 2) = c :=
      ⟨c / algebraMap L (w508860 hM ρ) (y b ^ 2), div_mul_cancel₀ c hA⟩
    refine ⟨V, by rw [w093242]; exact hc, ?_⟩
    obtain ⟨n, d, hd, w759487⟩ := hU (fun s => Option.elim s (e 0) fun j => e j.succ) b
    refine ⟨n, d, hd, ?_⟩
    have w688553 := hrw g M hM τ hτ L i y κ hκ w336326 F ρ hρ m₀ w912463 b e V hyb
      (by rw [smul_smul, w093242]; exact hc)
    let subst : w935068 g M ⊕ w935068 g M →
        MvPolynomial (Option (w935068 g M)) L :=
      Sum.elim (fun c => MvPolynomial.C (y c / y b)) (fun c => X (some c))
    let P : MvPolynomial (Option (w935068 g M)) L :=
      ((N₁ : MvPolynomial (Option (w935068 g M)) L) * X none) ^ n + ∑ j : Fin n,
        aeval subst (d j) * ((N₁ : MvPolynomial (Option (w935068 g M)) L) * X none) ^
          (n - 1 - (j : ℕ))
    let k : Option (w935068 g M) → w508860 hM ρ :=
      fun o => Option.elim o V (w944897 hM ρ)
    have w404882 : (⇑(aeval k : MvPolynomial _ L →ₐ[L] w508860 hM ρ).toRingHom ∘ subst) =
        Sum.elim (fun c => algebraMap L (w508860 hM ρ) (y c / y b))
          (w944897 hM ρ) := by
      funext s
      cases s <;> simp [subst, k]
    have w967363 : aeval k P = ((N₁ : w508860 hM ρ) * V) ^ n + ∑ j : Fin n,
          aeval (Sum.elim (fun c => algebraMap L (w508860 hM ρ) (y c / y b))
            (w944897 hM ρ)) (d j) *
            ((N₁ : w508860 hM ρ) * V) ^ (n - 1 - (j : ℕ)) := by
      simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, aeval_X]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      rw [← w404882, ← w104209]
      rfl
    rw [← w967363]
    apply hinj g M hM L i τ F ρ hτ hρ
    obtain ⟨hr, w000881⟩ := w372025 g M hM L i τ F ρ hτ hρ
    filter_upwards [w000881 _ P k, MeasureTheory.ae_all_iff.2 hr, w688553] with z hz w505982 w050157
    rw [hz]
    set t := (w304546 M τ z (w450659 hM))⁻¹
    set w479701 := fun o => w692027 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((k o : w508860 hM ρ) : F) z
    have hs : (⇑(eval₂Hom i w479701) ∘ subst) = Sum.elim
        (fun c => w667951 M τ c / w667951 M τ b)
        (fun c => w304546 M τ z c * t) := by
      funext s
      cases s with
      | inl c => simp [subst, hθ, map_div₀, mul_div_mul_left _ _ w336326]
      | inr c => simp [subst, w479701, k, w505982 c, div_eq_mul_inv, t]
    have w865778 : w479701 none =
        w127550 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b *
          t ^ (g + 1) := by
      simp [w479701, k, w050157, div_eq_mul_inv, inv_pow, t]
    show eval₂Hom i w479701 P = 0
    have w220495 : ∀ j, eval₂Hom i w479701 (aeval subst (d j)) = aeval (Sum.elim
        (fun c => w667951 M τ c / w667951 M τ b)
        (fun c => w304546 M τ z c * t)) (d j) := fun j => by
      rw [← hs]
      exact w104209 _ _ _
    simp only [P, map_add, map_pow, map_mul, map_natCast, map_sum, eval₂Hom_X', w220495, w865778]
    rw [show ∀ w : ℂ, (N₁ : ℂ) * (w * t ^ (g + 1)) = N₁ * w * t ^ (g + 1) from fun w => by ring,
      w907682 d hd (fun c => w667951 M τ c / w667951 M τ b)
        (fun c => w304546 M τ z c) t, w759487 τ hτ w055743 z, mul_zero]

  choose V hVW w833412 using key
  set x0 : K' := w587932 hM ρ (a 0)
  have hW : w439020 L' (fun j => (w587932 hM ρ (a j) : K')) =
      ∑ e : Fin (g + 1) → w935068 g M, (∏ j, algebraMap L' K' (a j (e j))) •
        ((algebraMap (w508860 hM ρ) K' (V e) * algebraMap L K' (y b ^ 2)) •
          m₀.w876779 L' K') := by
    rw [show (fun j => (w587932 hM ρ (a j) : K')) = fun j => ∑ c, algebraMap L' K' (a j c) *
        algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) from rfl, w354342]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hb := hbase g L (w508860 hM ρ) m₀ L' K' (fun j => w944897 hM ρ (e j)) _
      (hVW e)
    rw [map_mul, ← IsScalarTower.algebraMap_apply] at hb
    exact congrArg _ hb
  have w425502 : x0 ^ (g + 1) • exteriorPower.ιMulti K' g (fun j : Fin g =>
      KaehlerDifferential.D L' K' ((w587932 hM ρ (a j.succ) : K') / x0)) =
      w439020 L' (fun j => (w587932 hM ρ (a j) : K')) :=
    hq g L' K' (fun j => (w587932 hM ρ (a j) : K')) hx0
  have w713276 : algebraMap L K' (y b ^ 2) • m₀.w876779 L' K' ≠ 0 :=
    smul_ne_zero ((map_ne_zero _).2 (pow_ne_zero 2 hyb)) w365541
  have hβ : x0 ^ (g + 1) * β = ∑ e : Fin (g + 1) → w935068 g M,
      (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (w508860 hM ρ) K' (V e) := by
    apply smul_left_injective K' w713276
    simp only
    rw [← smul_smul, ← hdu, w425502, hW, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [mul_smul]
  have hY : ∀ c, algebraMap L K' (y c / y b) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inl (Or.inr ⟨c, rfl⟩))
  have hR : ∀ c, algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0 ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0)) :=
    fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hA : ∀ j c, algebraMap L' K' (a j c) ∈ Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0)) :=
    fun j c => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(j, c), rfl⟩)))
  have hint : ∀ e, IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0)))
      ((N₁ : K') * algebraMap (w508860 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    intro e
    obtain ⟨n, d, hd, hE⟩ := w833412 e
    refine w208665
      (fun j => aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) _ ?_
    have w390758 : ∀ j, algebraMap (Algebra.adjoin ℤ
        (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
          Set.range (fun w707046 : Fin (g + 1) × w935068 g M => algebraMap L' K' (a w707046.1 w707046.2)) ∪
          Set.range (fun c => algebraMap L K' (y c / y b)) ∪
          Set.range (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) / x0)))
        K' (aeval (Sum.elim (fun c => ⟨_, hY c⟩) (fun c => ⟨_, hR c⟩)) (d j)) =
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c) * x0⁻¹)) (d j) := by
      intro j
      rw [← RingHom.coe_coe (algebraMap _ K'), w104209]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [div_eq_mul_inv]
    simp only [w390758]
    rw [w907682 d hd (fun c => algebraMap L K' (y c / y b))
      (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c)) x0⁻¹]
    have w745764 : ((N₁ : K') * algebraMap (w508860 hM ρ) K' (V e)) ^ n + ∑ j : Fin n,
        aeval (Sum.elim (fun c => algebraMap L K' (y c / y b))
          (fun c => algebraMap (w508860 hM ρ) K' (w944897 hM ρ c))) (d j) *
        ((N₁ : K') * algebraMap (w508860 hM ρ) K' (V e)) ^ (n - 1 - (j : ℕ)) = 0 := by
      have h := congrArg (algebraMap (w508860 hM ρ) K') hE
      rw [map_zero] at h
      rw [← h]
      simp only [map_add, map_pow, map_mul, map_natCast, map_sum]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg₂ _ ?_ rfl
      rw [w104209]
      refine congrArg (fun f => aeval f (d j)) (funext fun s => ?_)
      cases s <;> simp [← IsScalarTower.algebraMap_apply]
    rw [w745764, mul_zero]
  have w205049 : (N₁ : K') * β = ∑ e : Fin (g + 1) → w935068 g M,
      (∏ j, algebraMap L' K' (a j (e j))) *
        ((N₁ : K') * algebraMap (w508860 hM ρ) K' (V e) * x0⁻¹ ^ (g + 1)) := by
    have hx : x0 ^ (g + 1) ≠ 0 := pow_ne_zero _ hx0
    have hβ' : β = (∑ e : Fin (g + 1) → w935068 g M,
        (∏ j, algebraMap L' K' (a j (e j))) * algebraMap (w508860 hM ρ) K' (V e)) *
          x0⁻¹ ^ (g + 1) := by
      rw [← hβ, inv_pow]
      field_simp
    rw [hβ', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [w205049]
  refine IsIntegral.sum _ fun e _ => IsIntegral.mul (IsIntegral.prod _ fun j _ => ?_) (hint e)
  exact isIntegral_algebraMap (x := (⟨_, hA j (e j)⟩ : Algebra.adjoin ℤ _))

end w439130.w611278
