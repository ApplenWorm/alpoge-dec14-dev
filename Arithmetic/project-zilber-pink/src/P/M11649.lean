import P.M28334
import P.M56834
import P.M60792

set_option autoImplicit false

noncomputable section
namespace w228282.w624930
open Matrix Complex w810138 w228282.w580425
open w228282.w642562 (w870640 w958879 w851393 w022064 v019152)
open w228282.w205746 (w816339 v998734 Le w733864 v873229)
open w228282.B (w914363 w097175 w569478 v054026 w283547)

variable {g r M : ℕ}

theorem w782765 (k : w870640) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : w870640,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem v113546 {ι : Type} (k : w870640) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : w870640), FiniteDimensional ℚ K → k ≤ K → ∃ K' : w870640, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : w870640, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem v796781 (h1 : v998734) {x : κ → ℂ} {y : κ' → ℂ} (hy : w851393 y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : w851393 x ∧ w958879 x ≤ w958879 y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem w320139 (h0 : v019152) {k : w870640} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : w816339 k x) (x0 : x ≠ 0) : w851393 x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem w141546 (h0 : v019152) {x : κ → ℂ} (h : w851393 x) : 0 ≤ w958879 x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem v224228 (h1 : v998734) {ι : Type} {x : κ → ℂ} (hx : w851393 x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, w851393 ![1, γ p] ∧ w958879 ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    w851393 (fun i => x i * ∏ p ∈ s, e p i) ∧ w958879 (fun i => x i * ∏ p ∈ s, e p i) ≤ w958879 x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨w087246, w105579⟩ := v796781 h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨w087246, w105579.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (w894543 : w907858) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) :
    T + v394629 g S ∈ w982834 g r ∧ v918804 (T + v394629 g S) = v918804 T ∧ w340883 (T + v394629 g S) = w340883 T ∧
      w833695 (T + v394629 g S) = w833695 T + S ∧ ∀ k : w247873 g r M, co M (T + v394629 g S) k = co M T k * ex (w914363 S k.1 / 2) := by
  obtain ⟨-, a2, -, w560602⟩ := (w894543 g r).1 T hT
  obtain ⟨w747348, w583709, w462446, w810668, -⟩ := (w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ (a2.add hS)
  rw [w560602]
  refine ⟨w747348, w583709, w462446, w810668, fun ⟨o, c⟩ => ?_⟩
  rw [B.w742262 w747348, B.w742262 hT, w583709, w462446, w810668, B.w659464, add_div, B.w958366, mul_assoc]

theorem w188774 (t : w570889 r → ℂ) (h : t none = 0) : ∃ S : w300491 r, S.IsSymm ∧ ∀ o, w914363 S o = t o := by
  obtain ⟨S, s1, s2, w624511⟩ : ∃ S : w300491 r, S.IsSymm ∧ (∀ i, S i i = t (B.v201174 i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.v201174 i) + t (B.v201174 j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.v201174 i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.v201174 i) + t (B.v201174 j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.v201174 j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [w914363, h, dotProduct, v054026, w097175, w283547, w569478]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [w914363, show v054026 (w097175 (some ⟨(i, i), h'⟩)) = _ from B.w723787 i]) (s2 i)
  · have e' : i < j := e
    have : v054026 (w097175 (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [v054026, w097175, w283547, w569478, a, e'.ne]
      · by_cases b : k = j
        · simp [v054026, w097175, w283547, w569478, b, e'.ne']
        · simp [v054026, w097175, w283547, w569478, a, b]
    have h2 : w914363 S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [w914363, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, w624511 i j e']
    ring

theorem w638361 : w983989 := by
  intro X h0 h1 w358304 hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := w358304 r
  have w894543 := X.w222759.2.2.1
  have w713276 : ∀ {g : ℕ}, ∀ T ∈ w982834 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (v918804 T) hT.2).1 (w340883 T *ᵥ w097175 o))
    exact ⟨i, by rw [B.w742262 hT]; exact mul_ne_zero hi (B.w714227 _)⟩
  have w143865 : ∀ {g : ℕ}, ∀ T ∈ w982834 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := w713276 T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, w986238⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (w247873 g₁ r M) * Fintype.card (w247873 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨w456038, w475049, w303567, w824431⟩ ⟨⟨_, w951282, w410407, tb⟩, _, sU, w041028⟩ ad w573381 => ?_⟩
  choose c hc using w713276 T₁ t₁
  obtain ⟨S₁, w877816, q₁⟩ := w188774 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) w894543 t₀ w877816.neg
  obtain ⟨u₁, w780697, w991243, u4, w801816⟩ := shift (M := M) w894543 t₁ w877816
  have w337609 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ w877816.neg
  rw [neg_neg] at w337609
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [w337609] at hz
  have hη : ∀ o, co M (T₁ + v394629 g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [w801816, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← w780697] at ad
  rw [← w991243] at w573381
  have w512593 := hc none
  clear w780697 w991243 w801816 q₁ w337609 hc
  generalize co M T₁ (none, c none) = η at hη w512593
  generalize T₁ + v394629 g₁ S₁ = T at u₁ u4 hz hη ad w573381
  have hj : ∀ o x y, ∃ j, co M (T₀ + v394629 g₀ (-S₁)) (o, x) * co M T (o, y) = co M (w398810 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + v394629 g₀ (-S₁)) i = co M (w398810 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = w022064 (co M (w398810 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := w713276 _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [w022064, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := w320139 h0 w824431 (w143865 _ w456038)
  have z0 := w141546 h0 az
  obtain ⟨w273546, w322294⟩ := v796781 h1 az (w143865 _ u₀) w512593 hx
  obtain ⟨ar, pr⟩ := w228282.w205746.I.w395087 h1 az z0
  obtain ⟨ay, w978985⟩ := v796781 h1 ar (w143865 _ u₁) (inv_ne_zero w512593) hy
  obtain ⟨w376235, w634831⟩ := w228282.w205746.I.w395087 h1 ay (w141546 h0 ay)
  have w949345 : w816339 k (co M (T₀ + v394629 g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ w512593, e, e']; exact w824431 j j'
  have ry : w816339 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero w512593), e, e']; exact div_mem (w824431 _ _) (w824431 _ _)
  obtain ⟨D, χ, w109557, D1, hχ, hL⟩ := ho L Y w951282 w041028
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : w300491 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * w833695 T).trace := ⟨_, rfl⟩
  have w851923 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have w352017 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [w986238, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) w352017
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have w085608 : w343542 (w733864 1 (0 : w228282.w772616 g₁ r ℤ)) = 0 := by ext i j; simp [w343542, w733864]
  have step : ∀ (p : Fin r × Fin r) (K : w870640), FiniteDimensional ℚ K → k ≤ K → ∃ K' : w870640, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      w851393 ![1, ex (S₂ p.1 p.2 / 2)] ∧ w958879 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (w958879 (w022064 (co M T)) + 1) := by
    intro p K w413455 w988597
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, w413455, w988597 w303567, fun i j => w988597 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos w352017))
      (sU.trans (Submodule.span_mono fun w ⟨w247127, Z, w187560, w850106⟩ => ⟨w247127, Z, fun i j => (w187560 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), w850106⟩))
      (fun w hw => by
        have := ad.2.2
        generalize w040329 (v918804 T) = w473444 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, w410407 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [w085608, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have w410163 : v873229 T (w733864 1 0) = w833695 T := by
      rw [v873229, w085608]; ext i j; simp [w601501, v708981]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * v873229 T (w733864 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.w118667, w410163, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have w314287 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := w782765 K₁ w314287 m₁
    have w637697 : w851393 ![1, ex (S₂ p.1 p.2 / 2)] := w320139 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, w637697, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ w637697).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (w141546 h0 w637697) (Nat.one_le_cast.2 w314287)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [w141546 h0 w376235]))))
  obtain ⟨K, w413455, w988597, w635076, w217705⟩ := v113546 k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → w247873 g₀ r M → ℂ := fun p i => ex (v054026 (w097175 i.1) p.1 * (S₂ p.1 p.2 * v054026 (w097175 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, v054026 (w097175 i.1) j = 0 ∨ v054026 (w097175 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [v054026, w097175, w283547, w569478]
      · simp only [v054026, w097175, w283547, w569478, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.w287139]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.w287139]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, w269817⟩ := shift (M := M) w894543 t₀ (w877816.neg.add w851923)
  have w784294 : co M (T₀ + v394629 g₀ (-S₁ + S₂)) = fun i => co M (T₀ + v394629 g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [w269817, (shift w894543 t₀ w877816.neg).2.2.2.2, B.w659464, add_div, B.w958366, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, w914363, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have w826941 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, w877816.neg.add w851923, ?_, w988597, w635076.trans ?_, ⟨v₀, w413455, w988597 w303567, fun i j => ?_⟩, ?_⟩
  · have := (w821985 ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (w833695 T) ((w894543 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [w826941, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w352017 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, w217705 p hp]
    rw [w784294, mul_div_mul_comm]
    exact mul_mem (w988597 (w949345 i j)) (div_mem (m i) (m j))
  · rw [w784294]
    refine (v224228 h1 w273546 (w143865 _ u₀) (fun p => (step p k w475049 le_rfl).elim fun _ h => h.2) (fun _ _ => B.w714227 _) he
      Finset.univ).2.trans ?_
    have w247127 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have w187560 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have w850106 := one_le_pow₀ (n := a) w247127
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right w187560 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ w247127 (Nat.le_add_left _ _)))) (by linarith))
    have w392929 := w634831.trans (mul_le_mul_of_nonneg_left (w978985.trans pr) (Nat.cast_nonneg _))
    rw [w826941, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at w392929
    generalize Fintype.card (w247873 g₁ r M) * Fintype.card (w247873 (g₀ + g₁) r M) = q at w392929 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at w850106 ⊢
    have w705478 : w958879 (w022064 (co M T)) + 1 ≤ ((q : ℝ) + 1) * (w958879 (co M (w398810 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left w705478 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans w850106)),
      mul_le_mul_of_nonneg_right w850106 z0]

end w228282.w624930
