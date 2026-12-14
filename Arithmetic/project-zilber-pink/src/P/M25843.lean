import P.M11904
import P.M16108
import P.M15912

set_option autoImplicit false
noncomputable section
namespace w175273.v528738
open Matrix Module w581521 w581521.L w581521.w063846 w581521.w234091
open w228282.w642562 (w870640 w022064 ht w909225 w654877 w337852 w521768 w773707 w930260 v019152)

def w655785 : Prop := ∀ ζ : ℂ, IsAlgebraic ℚ ζ → ∃ N : ℕ, 0 < N ∧ ∀ O σ, w521768 O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ

section
variable {k : w870640} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ}
theorem w322135 (h : w654877 k P s) (a : ∀ O, Q O → P O) (e : s ≤ s') : w654877 k Q s' := fun S hS =>
  (h S fun v w573381 => (hS v w573381).imp fun O c => ⟨a O c.1, c.2⟩).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
theorem w359202 (wt : w930260) (h : w654877 k P s) (h' : w654877 k P' s') (a : ∀ O, Q O → P O ∨ P' O) : w654877 k Q (s + s') := by
  have := (wt k).1 Bool Finset.univ (fun i => cond i P P') (fun i => cond i s s') Q (by rintro (_ | _) -; exacts [h', h])
    fun O _ c => (a O c).elim (fun c => ⟨true, Finset.mem_univ _, c⟩) fun c => ⟨false, Finset.mem_univ _, c⟩
  simpa using this
theorem w563246 {k' : w870640} (h : k' ≤ k) : ∃ _ : NumberField k', finrank ℚ k' ≤ finrank ℚ k :=
  have i := IntermediateField.inclusion_injective h
  have := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap i
  ⟨NumberField.of_module_finite ℚ _, LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap) i⟩
theorem w273571 : 0 ≤ w909225 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
theorem w846707 {κ : Type} [Fintype κ] (ξ : κ → k) : 0 ≤ ht ξ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
end

theorem v952775 {r c c' W q A A' B L H d n t : ℝ} (w575353 : 0 ≤ r) (c0 : 0 ≤ c) (w090228 : 0 ≤ c') (w087246 : 1 ≤ q) (A1 : 1 ≤ A) (w858269 : 0 ≤ B)
    (w763331 : 0 ≤ L) (t0 : 0 ≤ t) (d1 : 1 ≤ d) (n0 : 0 ≤ n) (w : 2 * r * c + 2 + c' + n ≤ W) (hA : W * q ^ 3 * A ≤ A')
    (ht : t = r * H / A' + B) (h : H ≤ c * (L + (c' + 1) * (d * q) ^ 2 + q * t)) :
    q ^ 3 * t + n ≤ L / A + W * q ^ 3 * (d ^ 2 + B) := by
  have rc : 0 ≤ r * c := mul_nonneg w575353 c0
  have w105579 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ w087246 (by omega)
  have w358612 : q ≤ q ^ 3 := le_self_pow₀ w087246 (by omega)
  have d2 : 1 ≤ d ^ 2 := one_le_pow₀ d1
  have w255117 : q ^ 3 ≤ q ^ 3 * A := le_mul_of_one_le_right (by positivity) A1
  have a0 : 0 < A' := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) hA
  obtain ⟨e, he⟩ : ∃ e, e = r * c / A' := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ div_nonneg rc a0.le
  have e1 : 2 * e * (q ^ 3 * A) ≤ 1 := by
    rw [he, show 2 * (r * c / A') * (q ^ 3 * A) = 2 * r * c * (q ^ 3 * A) / A' by ring, div_le_one a0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((mul_assoc W _ _).ge.trans hA)
  obtain ⟨F, hF⟩ : ∃ F, F = (c' + 1) * (d * q) ^ 2 := ⟨_, rfl⟩
  have w042989 : 0 ≤ F := by rw [hF]; positivity
  have w459039 : F ≤ (c' + 1) * (q ^ 3 * d ^ 2) := by
    rw [hF, mul_pow, mul_comm (d ^ 2)]; gcongr
  rw [← hF] at h
  have h1 : t ≤ e * (L + F + q * t) + B := by
    refine ht.trans_le (add_le_add ?_ le_rfl)
    rw [he, div_mul_eq_mul_div, mul_assoc]; gcongr
  have e2 : 2 * e * q ≤ 1 := (mul_le_mul_of_nonneg_left (w358612.trans w255117) (by positivity)).trans e1
  have w694113 : 2 * e * q ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left w255117 (by positivity)).trans e1
  have h2 : t ≤ 2 * e * (L + F) + 2 * B := by nlinarith [mul_le_mul_of_nonneg_right e2 t0]
  have h3 : 2 * e * q ^ 3 * L ≤ L / A := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right e1 w763331]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right w694113 w042989
  have g : 1 ≤ q ^ 3 * d ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) d2
  have w911673 := mul_le_mul_of_nonneg_right (show c' + 1 + n ≤ W by linarith) (show 0 ≤ q ^ 3 * d ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (show 0 ≤ q ^ 3 * B by positivity)
  nlinarith [mul_le_mul_of_nonneg_left g n0]

theorem v761359 (wt : w930260) (h0 : v019152) (f1 : w230523.w459039) (un : w655785) (w391106 : w573373) (m0 : v132643) (hK : K) (w482155 : w706953) (w845117 : w970778) {S : w911996}
    (sz : w999093 S) (D : w063846) : ∃ W : ℕ, ∀ y y' x (k₀ k : w870640) [NumberField k₀] [NumberField k] b (Q : Finset (w295602 D.n ℝ))
      (A A' B q : ℝ), (S.C D).w231743 k₀ y → k₀ ≤ k → (S.C D).w231743 k y' → D.v970510 b x → y ∈ D.v460018 b x →
      (∀ σ u, (S.C D).w180751 σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).w180751 σ x x' v) →
      (∀ x' (k : w870640) [NumberField k] ξ, w830832 (S.C D) x k ξ → (S.C D).w231743 k x' → w654877 k (fun O => H.w839332 (S.C D) x O ∨
        (w337852 (w022064 ((S.C D).θ 3 x)) (w022064 ((S.C D).θ 3 x')) O ∧ x' ∉ w059429 (D.w499190 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ w059429 (D.w499190 3) (D.v460018 b x) ∨
        w654877 k (w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y'))) (w909225 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  obtain ⟨c₂, sz⟩ := sz D
  obtain ⟨c₃, w845117⟩ := w845117
  have w374330 := @v959090 D
  set C := S.C D with hC
  obtain ⟨w053045, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨N, w314287, un⟩ := un _ hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have w575353 : 0 ≤ r := by rw [hr]; positivity
  refine ⟨⌈2 * r * |c₂| + 2 + |c₃| + Real.log N⌉₊, fun y y' x k₀ k _ _ b Q A A' B q i₀ w219224 i' w370229 hy hQ w570589 A1 w160042 w858269 hq hA => ?_⟩
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := w370229.1.1
  let ρ := fun z => w022064 (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := w538610 m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, w097138 h m'⟩
  have w400965 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have w979360 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((w400965 σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ w979360
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, w506766⟩ := w563246 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : w870640) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.w231743 E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg w575353 (w846707 _)) w160042) w858269
  have R : ∀ (E : w870640) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      w654877 E (fun O => H.w839332 C x O ∨ w337852 (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine w322135 (w570589 z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((w041353 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (w053045.model.ne x hx) fun _ => rfl).2.trans ?_) w160042) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (w053045.model.ne x hx) fun _ => rfl).1 w575353
  have w729349 : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast w506766.trans d₁) (mul_le_mul (Nat.cast_le.2 (w563246 w219224).2) ((le_add_of_nonneg_right zero_le_one).trans w729349)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := w845117 k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ w773707 k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ w979360 σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := w400965 σ a
    rw [← e] at h ne ⊢
    exact w322135 (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (w322135 (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have w694113 : ht ξ ≤ |c₂| * (w909225 k₀ + (|c₃| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg w273571 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self c₃) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ w773707 k₀ (ρ x) \ {ρ x}))) le_rfl).trans w729349) t0
    linarith
  let w421579 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, w908345, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, w421579 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, w421579 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨w617143, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (w617143.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have w033666 := (wt k).1 _ (T.filter fun η => ∃ σ, w421579 σ ∧ η = fun i => σ (ρ x i)) (fun η => w337852 (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, w521768 O σ ∧ w421579 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := w097138 s.1 m
      obtain ⟨E, _, l, w544493, w597002⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨w979360 τ fun a ha => h a (w219224 ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (w544493.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le w908345)))))) (w322135 (R E (w219224.trans l)
          (fun i => w597002 (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => w597002 (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := w538610 m0 s.1 hx hx (o.symm.trans e)
      exact w374330 w391106 m0 hK w482155 w370229 hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine w322135 (w359202 wt w033666 ((wt k).2.1 N w314287) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (v952775 w575353 (abs_nonneg _) (abs_nonneg _) (by linarith) A1 w858269 w273571 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) (Nat.le_ceil _) hA ht' w694113))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans w908345)).trans_eq (by ring)
end w175273.v528738
