import P.M77314
import P.M43994

namespace E291425.w062698
open MvPolynomial NumberField Height Filter
noncomputable section
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra w687479 Φ] (σ : v623521 U Φ) (t : Φ)

def w820043 (P : ∀ (K : Subfield w687479) [NumberField K], ℕ → FinitePlace K → Prop) : Prop :=
  ∃ G' : Finset Φ, ∀ (K : Subfield w687479) [NumberField K], (∀ g ∈ G', g ∈ σ.v763995 K) →
    ∃ T₁ : Finset (FinitePlace K), ∀ᶠ n in U, ∀ w ∉ T₁, w (σ.w156992 K n t) ≤ 1 → P K n w

variable {σ t} {P Q : ∀ (K : Subfield w687479) [NumberField K], ℕ → FinitePlace K → Prop}

theorem w820043.mono (h : w820043 σ t P) (hPQ : ∀ (K : Subfield w687479) [NumberField K] n w, P K n w → Q K n w) : w820043 σ t Q :=
  h.imp fun _ h K _ hK => (h K hK).imp fun _ h => h.mono fun n h w hw hi => hPQ K n w (h w hw hi)

theorem w931821 {ι : Type} [Finite ι] {P : ι → ∀ (K : Subfield w687479) [NumberField K], ℕ → FinitePlace K → Prop}
    (h : ∀ i, w820043 σ t (P i)) : w820043 σ t fun K _ n w => ∀ i, P i K n w := by
  classical
  have := Fintype.ofFinite ι
  choose G hG using h
  refine ⟨Finset.univ.biUnion G, fun K _ hK => ?_⟩
  choose T hT using fun i => hG i K fun g hg => hK g (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg⟩)
  exact ⟨Finset.univ.biUnion T, (eventually_all.2 hT).mono fun n h w hw hi i =>
    h i w (fun h' => hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h'⟩)) hi⟩

theorem w820043.v873474 (h : w820043 σ t P) (h' : w820043 σ t Q) : w820043 σ t fun K _ n w => P K n w ∧ Q K n w := by
  classical
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  refine ⟨G ∪ G', fun K _ hK => ?_⟩
  obtain ⟨T, hT⟩ := hG K fun g hg => hK g (Finset.mem_union_left _ hg)
  obtain ⟨T', hT'⟩ := hG' K fun g hg => hK g (Finset.mem_union_right _ hg)
  exact ⟨T ∪ T', (hT.and hT').mono fun n h w hw hi => ⟨h.1 w (fun e => hw (Finset.mem_union_left _ e)) hi,
    h.2 w (fun e => hw (Finset.mem_union_right _ e)) hi⟩⟩

theorem w495832 {ι : Type} [Fintype ι] (y : ι → Φ) (A B : MvPolynomial ι ℤ) (h : aeval y A = aeval y B) :
    w820043 σ t fun K _ n _ => aeval (fun i => σ.w156992 K n (y i)) A = aeval (fun i => σ.w156992 K n (y i)) B := by
  classical
  refine ⟨Finset.univ.image y, fun K _ hK => ⟨∅, ?_⟩⟩
  have hy := fun i => hK _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  exact ((σ.w161107 y hy A).and (σ.w161107 y hy B)).mono fun n hn _ _ _ =>
    hn.1.symm.trans ((congrArg (σ.w156992 K n) h).trans hn.2)

theorem w726069 (σ : v623521 U Φ) (K : Subfield w687479) (c : w687479) :
    ∀ᶠ n in U, σ.w156992 K n (algebraMap w687479 Φ c) = v105279 K c := (σ.const c).mono fun _ h => congrArg (v105279 K) h

theorem w713794 {K : Type} [Field K] [NumberField K] (c : K) :
    ∃ T : Finset (FinitePlace K), ∀ w ∉ T, w c ≤ 1 := by
  by_cases h : c = 0
  · exact ⟨∅, fun w _ => by rw [h, map_zero]; exact zero_le_one⟩
  · exact ⟨(w694172 h).toFinset, fun w hw => (not_not.1 ((w694172 h).mem_toFinset.not.1 hw)).le⟩

theorem w933365 {g : Φ} (hg : g ∈ Algebra.adjoin w687479 {t}) : w820043 σ t fun K _ n w => w (σ.w156992 K n g) ≤ 1 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact ⟨∅, fun K _ _ => ⟨∅, .of_forall fun n w _ h => Set.mem_singleton_iff.1 hx ▸ h⟩⟩
  | algebraMap c =>
    refine ⟨∅, fun K _ _ => (w713794 (v105279 K c)).imp fun T hT => (w726069 σ K c).mono fun n h w hw _ => ?_⟩
    beta_reduce
    rw [h]
    exact hT w hw
  | add x y _ _ hx hy =>
    refine ((hx.v873474 hy).v873474 (w495832 ![x, y, x + y] (X 2) (X 0 + X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.w156992 K n (x + y) = σ.w156992 K n x + σ.w156992 K n y := by simpa using h.2
    rw [e]
    exact (w.add_le _ _).trans (max_le h.1.1 h.1.2)
  | mul x y _ _ hx hy =>
    refine ((hx.v873474 hy).v873474 (w495832 ![x, y, x * y] (X 2) (X 0 * X 1) (by simp))).mono fun K _ n w h => ?_
    have e : σ.w156992 K n (x * y) = σ.w156992 K n x * σ.w156992 K n y := by simpa using h.2
    rw [e, map_mul]
    exact mul_le_one₀ h.1.1 (apply_nonneg _ _) h.1.2

theorem w745503 {K ι : Type} [Field K] [NumberField K] (w : FinitePlace K) (s : Finset ι) (f : ι → K) {c : ℝ}
    (hc : 0 < c) (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (fun x => w x < c) (fun a b ha hb => (w.add_le a b).trans_lt (max_lt ha hb))
    (by rwa [map_zero]) h

theorem w298573 {g : Φ} (hg : IsIntegral (Algebra.adjoin w687479 {t}) g) :
    w820043 σ t fun K _ n w => w (σ.w156992 K n g) ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hg
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    Finset.sum_range] at h0
  refine ((w931821 fun i : Fin p.natDegree => w933365 (σ := σ) (p.coeff i).2).v873474
    (w495832 (fun o : Option (Fin p.natDegree) => o.elim g fun i => (p.coeff i : Φ)) (-X none ^ p.natDegree)
      (∑ i : Fin p.natDegree, X (some i) * X none ^ (i : ℕ)) ?_)).mono fun K _ n w h => not_lt.1 fun hlt => ?_
  · simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some]
    exact neg_eq_of_add_eq_zero_left h0
  · have e := h.2
    simp only [map_neg, map_pow, map_sum, map_mul, aeval_X, Option.elim_none, Option.elim_some] at e
    have := w745503 w Finset.univ (fun i : Fin p.natDegree => σ.w156992 K n (p.coeff i) * σ.w156992 K n g ^ (i : ℕ))
      (pow_pos (zero_lt_one.trans hlt) p.natDegree) fun i _ => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (by positivity) (h.1 i)).trans_lt (pow_lt_pow_right₀ hlt i.2)
    rw [← e, map_neg_eq_map, map_pow] at this
    exact lt_irrefl _ this

variable [w030724 w687479 Φ] (ht : Transcendental w687479 t)
include ht

theorem w558381 {f : Φ} (hf : f ≠ 0) (Z : Finset (w877358 w687479 Φ)) (w512847 : ∀ v : w877358 w687479 Φ, v.w961495 f 1 → v ∈ Z)
    {κ : Type} [Finite κ] (γ : Z → κ → Φ) (h0 : ∀ z k, ∀ v : w877358 w687479 Φ, v.w961495 t 0 → v.w961495 (γ z k) 0)
    (h1 : ∀ (z : Z) k, z.1.w961495 (γ z k) 1) :
    w820043 σ t fun K _ n w => w (σ.w156992 K n f) < 1 → ∃ z, ∀ k, w (σ.w156992 K n (γ z k)) < 1 := by
  classical
  obtain ⟨N, hN⟩ := Finite.exists_le fun z : Z => (z.1.v121985 f).toNat
  have key : ∀ ch : Z → κ, w820043 σ t fun K _ n w => w (σ.w156992 K n f) < 1 → ∃ z, w (σ.w156992 K n (γ z (ch z))) < 1 := fun ch => by
    have hb : IsIntegral (Algebra.adjoin w687479 {t}) ((∏ z, γ z (ch z)) ^ N * f⁻¹) := (w466619 ht _).2 fun v w573381 => by
      have h2 := v.w271392 f⁻¹
      rw [w877358.w926864] at h2
      by_cases w334929 : v ∈ Z
      · have h3 := w877358.w961495.v227210 (v := v) (s := Finset.univ) (u := fun z => γ z (ch z))
          (n := fun z : Z => if z = ⟨v, w334929⟩ then 1 else 0) fun z _ => by
            beta_reduce
            split_ifs with e
            · subst e
              exact h1 ⟨v, w334929⟩ _
            · exact h0 _ _ v w573381
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h3
        have h4 : (v.v121985 f).toNat ≤ N := hN ⟨v, w334929⟩
        exact ((h3.pow N).mul h2).mono (by omega)
      · have h3 := w877358.w961495.v227210 (v := v) (s := Finset.univ) (u := fun z => γ z (ch z)) (n := fun _ => 0)
          fun z _ => h0 _ _ v w573381
        have h4 := mt (v.v364476 hf).2 (mt (w512847 v) w334929)
        rw [Finset.sum_const_zero] at h3
        exact ((h3.pow N).mul h2).mono (by omega)
    refine ((w298573 hb).v873474 (w495832 (Sum.elim (fun z => γ z (ch z)) ![f, (∏ z, γ z (ch z)) ^ N * f⁻¹])
      ((∏ z : Z, X (.inl z)) ^ N) (X (.inr 1) * X (.inr 0)) (by simp [hf]))).mono fun K _ n w h hlt => ?_
    have e := congrArg w h.2
    simp only [map_pow, map_prod, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val] at e
    by_contra hno
    refine (mul_lt_one_of_nonneg_of_lt_one_right h.1 (apply_nonneg _ _) hlt).not_ge (e ▸ one_le_pow₀ ?_)
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun z _ => not_lt.1 fun h => hno ⟨z, h⟩
  refine (w931821 key).mono fun K _ n w h hlt => by_contra fun hno => ?_
  push Not at hno
  choose ch hch using hno
  obtain ⟨z, hz⟩ := h ch hlt
  exact hz.not_ge (hch z)

theorem w084858 {f : Φ} (hf : f ≠ 0) (Z : Finset (w877358 w687479 Φ)) (w512847 : ∀ v : w877358 w687479 Φ, v.w961495 f 1 → v ∈ Z)
    (w272961 : ∀ v ∈ Z, v.w961495 t 0) (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : w877358 w687479 Φ, v.w961495 t 0 → v.w961495 g 0) :
    w820043 σ t fun K _ n w => w (σ.w156992 K n f) < 1 →
      ∃ v ∈ Z, ∀ g ∈ G, ∀ M : ℕ, v.w961495 g M → w (σ.w156992 K n g) ≤ (w225675 w)⁻¹ ^ M := by
  have hτ : ∀ z : Z, ∃ τ, IsIntegral (Algebra.adjoin w687479 {t}) τ ∧ z.1.w961495 τ 1 ∧ ¬ z.1.w961495 τ 2 := fun z => by
    have h1 : z.1.w961495 z.1.w405995 1 := (z.1.v364476 z.1.w366030).2 z.1.w732602.ge
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.w340079 ht (w272961 _ z.2) (h1.mono zero_le_one)
    refine ⟨b, hb, e ▸ h1.mul ((w466619 ht s).1 hs _ (w272961 _ z.2)), fun h => ?_⟩
    have h2 := h.v121055 (h1.mul hs1)
    rw [← e, ← mul_sub, sub_sub_cancel, mul_one, z.1.v364476 z.1.w366030, z.1.w732602] at h2
    omega
  choose τ w551961 hτ1 hτ2 using hτ
  have hfr : ∀ (z : Z) (g : G), ∃ b s, IsIntegral (Algebra.adjoin w687479 {t}) b ∧ IsIntegral (Algebra.adjoin w687479 {t}) s ∧
      z.1.w961495 (s - 1) 1 ∧ g * s = b * τ z ^ (z.1.v121985 g).toNat := fun z g => by
    have h0 : τ z ≠ 0 := fun e => hτ2 z (e ▸ z.1.w874764 _)
    have h1 : z.1.w961495 (τ z)⁻¹ (-1) := (z.1.v364476 (inv_ne_zero h0)).2 (by
      have := mt (z.1.v364476 h0).2 (hτ2 z)
      rw [w877358.w926864]
      omega)
    have h2 : z.1.w961495 g (z.1.v121985 g).toNat := z.1.w520643.2 ((z.1.w520643.1 (hG g g.2 _ (w272961 _ z.2))).imp_right fun h => by
      omega)
    obtain ⟨b, s, hb, hs, hs1, e⟩ := z.1.w340079 ht (w272961 _ z.2) ((h2.mul (h1.pow (z.1.v121985 g).toNat)).mono (by omega))
    refine ⟨b, s, hb, hs, hs1, ?_⟩
    rw [← e, mul_right_comm, mul_assoc g.1, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
  choose b s hb hs hs1 e using hfr
  refine (((w558381 (σ := σ) ht hf Z w512847 (fun z (o : Option G) => o.elim (τ z) fun g => s z g - 1) ?_ ?_).v873474
    (w495832 ![(0 : Φ)] (X 0) 0 (by simp))).v873474 ((w931821 fun z => w931821 fun g => w298573 (hb z g)).v873474
    (w931821 fun z => w931821 fun g : G => w495832 ![g.1, s z g - 1, b z g, τ z] (X 0 * (X 1 + 1))
      (X 2 * X 3 ^ (z.1.v121985 g).toNat) (by simpa using e z g)))).mono fun K _ n w h hlt => ?_
  · rintro z (_ | g) v w573381
    exacts [(w466619 ht _).1 (w551961 z) v w573381, ((w466619 ht _).1 (hs z g) v w573381).v121055 v.w520859]
  · rintro z (_ | g)
    exacts [hτ1 z, hs1 z g]
  obtain ⟨z, hz⟩ := h.1.1 hlt
  have hN := w763459 w
  refine ⟨z, z.2, fun g hg M hM => ?_⟩
  rcases z.1.w520643.1 hM with rfl | hM
  · have : σ.w156992 K n 0 = 0 := by simpa using h.1.2
    rw [this, map_zero]
    positivity
  have e1 := congrArg w (h.2.2 z ⟨g, hg⟩)
  simp only [map_pow, map_mul, map_add, map_one, aeval_X, Matrix.cons_val] at e1
  have e2 : 1 ≤ w (σ.w156992 K n (s z ⟨g, hg⟩ - 1) + 1) := by
    have := w.add_le (σ.w156992 K n (s z ⟨g, hg⟩ - 1) + 1) (-σ.w156992 K n (s z ⟨g, hg⟩ - 1))
    rw [add_neg_cancel_comm, map_one, map_neg_eq_map] at this
    exact (le_max_iff.1 this).resolve_right (hz (some ⟨g, hg⟩)).not_ge
  calc w (σ.w156992 K n g) ≤ _ := le_mul_of_one_le_right (apply_nonneg _ _) e2
    _ = _ := e1
    _ ≤ w (σ.w156992 K n (τ z)) ^ (z.1.v121985 g).toNat := mul_le_of_le_one_left (by positivity) (h.2.1 z ⟨g, hg⟩)
    _ ≤ (w225675 w)⁻¹ ^ (z.1.v121985 g).toNat := pow_le_pow_left₀ (apply_nonneg _ _) (w179779 w (hz none)) _
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN.le) (by omega)

omit [w030724 w687479 Φ] ht in
theorem w698148 {K κ : Type} [Field K] [NumberField K] [Fintype κ] (a : ℕ) (c : Fin (a + 1) × κ → K) :
    ∃ C : ℝ, ∀ (x : K) (ω : κ → K),
      logHeight₁ (∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2)) ≤ a * logHeight₁ x + ∑ j, logHeight₁ (ω j) + C := by
  obtain ⟨C₁, h1⟩ := logHeight_eval_le' (K := K) (N := a)
    (p := fun i : Fin (a + 1) => (X 0 ^ (i : ℕ) * X 1 ^ (a - i) : MvPolynomial (Fin 2) K)) fun i => by
      have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (a - i))
      rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)] at this
  obtain ⟨C₂, h2⟩ := logHeight_eval_le' (K := K) (N := 1)
    (p := ![∑ p, C (c p) * X (p.1, some p.2), (X (0, none) : MvPolynomial (Fin (a + 1) × Option κ) K)])
    (Fin.forall_fin_two.2 ⟨IsHomogeneous.sum _ _ _ fun p _ => isHomogeneous_C_mul_X _ _, isHomogeneous_X _ _⟩)
  refine ⟨C₁ + C₂, fun x ω => ?_⟩
  have e1 := h1 ![x, 1]
  have e2 := h2 fun p => x ^ (p.1 : ℕ) * p.2.elim 1 ω
  have w694113 := w084624 (fun o : Option κ => o.elim 1 ω) (j := none) one_ne_zero
  have w033666 : (fun j => eval (fun p : Fin (a + 1) × Option κ => x ^ (p.1 : ℕ) * p.2.elim 1 ω)
      (![∑ p, C (c p) * X (p.1, some p.2), X (0, none)] j)) = ![∑ p, c p * (x ^ (p.1 : ℕ) * ω p.2), 1] := by
    funext j
    fin_cases j <;> simp
  rw [w033666, ← logHeight₁_eq_logHeight, logHeight_fun_mul_eq (x := fun i : Fin (a + 1) => x ^ (i : ℕ))
    (fun h => by simpa using congrFun h 0) (y := fun o : Option κ => o.elim 1 ω) fun h => by simpa using congrFun h none]
    at e2
  simp only [map_mul, map_pow, eval_X, Matrix.cons_val, one_pow, mul_one, ← logHeight₁_eq_logHeight] at e1
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, div_one, logHeight₁_one, zero_add] at w694113
  push_cast at e2
  linarith

theorem w019377 : ∃ c : ℝ, ∀ (S : Finset (w877358 w687479 Φ)) (M : ℕ), (∀ v ∈ S, v.w961495 t 0) → ∃ (A : Φ) (G' : Finset Φ),
    (∀ v : w877358 w687479 Φ, v.w961495 t 0 → v.w961495 A 0) ∧ (∀ v ∈ S, v.w961495 A M) ∧
    ∀ (K : Subfield w687479) [NumberField K], (∀ g ∈ G', g ∈ σ.v763995 K) → ∃ C : ℝ, ∀ᶠ n in U, σ.w156992 K n A ≠ 0 ∧
      logHeight₁ (σ.w156992 K n A) ≤ (M * (S.card / v957260 w687479 t) + c) * logHeight₁ (σ.w156992 K n t) + C := by
  classical
  obtain ⟨ω, hω, hli⟩ := w861533 ht
  choose c G hc using fun j => σ.v050269 ht (ω j)
  refine ⟨∑ j, c j, fun S M hS => ?_⟩
  have hδ := v625252 ht
  have hm : ∀ v : w877358 w687479 Φ, v.w961495 t 0 → ∀ p : Fin (M * S.card / v957260 w687479 t + 1) × Fin (v957260 w687479 t),
      v.w961495 (t ^ (p.1 : ℕ) * ω p.2) 0 := fun v w573381 p => by
    simpa using (w573381.pow p.1).mul ((w466619 ht _).1 (hω p.2) v w573381)
  obtain ⟨e, he0, he⟩ := w473078 _ S M (fun v w573381 => hm v (hS v w573381)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm _ (v957260 w687479 t)]
    exact Nat.lt_mul_div_succ _ hδ)
  have ha : ((M * S.card / v957260 w687479 t : ℕ) : ℝ) ≤ M * (S.card / v957260 w687479 t) := by
    rw [← mul_div_assoc, ← Nat.cast_mul]
    exact Nat.cast_div_le
  generalize M * S.card / v957260 w687479 t = a at hm e he0 he ha
  have w671926 : ∑ p : Fin (a + 1) × Fin (v957260 w687479 t), e p • (t ^ (p.1 : ℕ) * ω p.2) ≠ 0 := fun h =>
    he0 (funext (Fintype.linearIndependent_iff.1 (hli.comp (Prod.map Fin.val id)
      (Fin.val_injective.prodMap Function.injective_id)) e h))
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p : Fin (a + 1) × Fin (v957260 w687479 t), e p • (t ^ (p.1 : ℕ) * ω p.2) := ⟨_, rfl⟩
  let y : (Fin (a + 1) × Fin (v957260 w687479 t)) ⊕ Option (Fin (v957260 w687479 t)) → Φ :=
    Sum.elim (fun p => algebraMap w687479 Φ (e p)) fun o => o.elim t ω
  refine ⟨A, insert A (Finset.univ.image y ∪ Finset.univ.biUnion G),
    fun v w573381 => hA ▸ w877358.w961495.v078602 fun p _ => (hm v w573381 p).smul _, hA ▸ he, fun K _ hK => ?_⟩
  obtain ⟨C, hC⟩ := w698148 a fun p => v105279 K (e p)
  have h1 := σ.w161107 y (fun i => hK _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image_of_mem y (Finset.mem_univ i)))))
    (∑ p, X (.inl p) * (X (.inr none) ^ (p.1 : ℕ) * X (.inr (some p.2))))
  have h2 := eventually_all.2 fun j => hc j K fun g hg => hK g (Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hg⟩)))
  have h3 : ∀ᶠ n in U, σ.val n A ∈ K := hK A (Finset.mem_insert_self _ _)
  simp only [map_sum, map_mul, map_pow, aeval_X, y, Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some,
    ← Algebra.smul_def, ← hA] at h1
  refine ⟨C, ?_⟩
  filter_upwards [h1, h2, h3, σ.v422543 (hA ▸ w671926 : A ≠ 0), eventually_all.2 fun p => w726069 σ K (e p)]
    with n e1 e2 w694113 w033666 w574061
  refine ⟨fun h => w033666 ((w792752 w694113).symm.trans (congrArg Subtype.val h)), ?_⟩
  have w727708 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  have w586233 := mul_le_mul_of_nonneg_right ha (zero_le_logHeight₁ (σ.w156992 K n t))
  have w734877 := hC (σ.w156992 K n t) fun j => σ.w156992 K n (ω j)
  rw [← Finset.sum_mul] at w727708
  simp only [w574061] at e1
  rw [e1]
  linarith

end
end E291425.w062698
