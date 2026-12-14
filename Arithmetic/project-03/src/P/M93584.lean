module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w413035
open Finset Real NumberField IsDedekindDomain Module w439130.V.w618655 w387988.w898504
open scoped Classical

noncomputable def w022087 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) : ℝ :=
  ∑ q ∈ S with (x = 1 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (x - 1)), (Δ q : ℝ) / 3 * w370835 q / finrank ℚ K

theorem w000244 {σ τ F : Type} [CommRing F] {ι : σ → τ} (hι : Function.Injective ι)
    {v : τ → F} {e E : ℕ} (he : e ≤ E) (h : w536890 e (v ∘ ι)) : w536890 E v := by
  obtain ⟨H, w152520, ⟨w795580, w639332⟩, w000881⟩ := h
  refine ⟨MvPolynomial.rename ι H, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro h0
    apply w152520
    apply MvPolynomial.rename_injective ι hι
    simpa using h0
  · exact (MvPolynomial.totalDegree_rename_le ι H).trans (w795580.trans he)
  · rw [MvPolynomial.support_rename_of_injective hι,
      Finset.sum_image (fun a _ b _ hab => Finsupp.mapDomain_injective hι hab)]
    simp only [MvPolynomial.coeff_rename_mapDomain ι hι]
    exact w639332.trans (Nat.pow_le_pow_right (by norm_num) he)
  · rw [MvPolynomial.aeval_rename]
    exact w000881

private theorem w735406 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) :
    0 ≤ w370835 q :=
  Real.log_natCast_nonneg _

private theorem w536914 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (x : K) :
    w022087 S Δ x ≤ (∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K / 3 := by
  calc w022087 S Δ x ≤ ∑ q ∈ S, (Δ q : ℝ) / 3 * w370835 q / finrank ℚ K :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
          div_nonneg (mul_nonneg (by positivity) (w735406 q)) (by positivity)
    _ = _ := by
        rw [Finset.sum_div, Finset.sum_div]
        exact Finset.sum_congr rfl fun q _ => by ring

private theorem w663510 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ v818239 x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem w620740 {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K)) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) : v121985 q (x / y) = v121985 q x - v121985 q y := by
  unfold v121985
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem w265627 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (T B : ℝ)
    (w459090 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
      ¬ w536890 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (w961853 : ∀ i, v i ≠ 0) (w651042 : ∀ i, ∀ q ∉ S, v121985 q (v i) = 0)
    (w647923 : ¬ w536890 E v) (w313712 : ∀ j : Fin k, v j.succ ≠ 1) (hs : v818239 (v 0) ≤ T) :
    ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => v818239 (v j.succ) ≤ T), w022087 S Δ (v j.succ) ≤ B := by
  set J := (univ : Finset (Fin k)).filter (fun j => v818239 (v j.succ) ≤ T) with w513829
  set emb := J.orderEmbOfFin rfl
  set u : Fin #J → K := fun i => v (emb i).succ with hu
  have hsum : ∀ f : K → ℝ, ∑ j ∈ J, f (v j.succ) = ∑ i, f (u i) := by
    intro f
    calc ∑ j ∈ J, f (v j.succ) = ∑ j ∈ (univ : Finset (Fin #J)).map emb.toEmbedding, f (v j.succ) := by
          rw [Finset.map_orderEmbOfFin_univ J rfl]
      _ = ∑ i, f (u i) := Finset.sum_map _ _ _
  have w506181 : #J ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  have hinj : Function.Injective
      (fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (hab.symm : (emb b).succ = 0) (Fin.succ_ne_zero _)
    · exact absurd (hab : (emb a).succ = 0) (Fin.succ_ne_zero _)
    · exact congrArg some (emb.injective (Fin.succ_injective _ hab))
  have hcomp : (v ∘ fun o : Option (Fin #J) => o.elim (0 : Fin (k + 1)) fun i => (emb i).succ) =
      fun o : Option (Fin #J) => o.elim (v 0) u := by
    funext o
    cases o <;> rfl
  have key := w459090 #J w506181 (v 0) u (w961853 0) (fun i => ⟨w961853 _, w313712 _⟩)
    (fun q hq => ⟨w651042 0 q hq, fun i => w651042 _ q hq⟩) hs
    (fun i => (Finset.mem_filter.1 (J.orderEmbOfFin_mem rfl i)).2)
    (fun h => w647923 (w000244 hinj le_rfl (by rw [hcomp]; exact h)))
  rw [hsum]
  refine le_trans ?_ key
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum fun q hq => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun q _ _ =>
      div_nonneg (mul_nonneg (le_max_left _ _) (w735406 q)) (by positivity))
  have h3 : (Δ q : ℤ) ≤ 3 * v121985 q (u i - 1) := ((Finset.mem_filter.1 hq).2).resolve_left (w313712 _)
  have w977972 : (Δ q : ℝ) ≤ 3 * (v121985 q (u i - 1) : ℝ) := by exact_mod_cast h3
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (w735406 q)
  exact le_max_of_le_right (by linarith)

private theorem w455468 {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (k E : ℕ) (ρ T B : ℝ)
    (w401770 : 0 ≤ ρ) (hρ : ∀ x, w022087 S Δ x ≤ ρ / 3) (hT : 0 < T) (hB : 0 ≤ B)
    (w459090 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
      ¬ w536890 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤ B)
    (v : Fin (k + 1) → K) (w961853 : ∀ i, v i ≠ 0) (w651042 : ∀ i, ∀ q ∉ S, v121985 q (v i) = 0) :
    ∑ j : Fin k, w022087 S Δ (v j.succ) ≤ B + k * ρ / 3 * ((if w536890 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + v818239 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, v818239 (v j.succ) / T := by
  have hnn : 0 ≤ ∑ j : Fin k, v818239 (v j.succ) / T :=
    Finset.sum_nonneg fun j _ => div_nonneg (w663510 _) hT.le
  have w802658 : 0 ≤ (if w536890 E v then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have hi1 : 0 ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have w767044 : 0 ≤ v818239 (v 0) / T := div_nonneg (w663510 _) hT.le
  have w615223 : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) w401770) (by norm_num)
  have w600184 : 0 ≤ ρ / 3 := by linarith
  by_cases w373821 : w536890 E v ∨ (∃ j : Fin k, v j.succ = 1) ∨ T < v818239 (v 0)
  · have w264725 : ∑ j : Fin k, w022087 S Δ (v j.succ) ≤ k * ρ / 3 := by
      have := Finset.sum_le_card_nsmul (univ : Finset (Fin k)) (fun j => w022087 S Δ (v j.succ)) (ρ / 3)
        fun j _ => hρ _
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have h1 : 1 ≤ (if w536890 E v then (1 : ℝ) else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + v818239 (v 0) / T := by
      rcases w373821 with h | ⟨j, hj⟩ | h
      · simp only [h, ↓reduceIte]
        linarith
      · have : (1 : ℝ) ≤ ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) := by
          calc (1 : ℝ) = if v j.succ = 1 then 1 else 0 := by simp [hj]
            _ ≤ _ := Finset.single_le_sum (f := fun j : Fin k => if v j.succ = 1 then (1 : ℝ) else 0)
                (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        linarith
      · have : 1 < v818239 (v 0) / T := (one_lt_div hT).2 h
        linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 w615223, mul_nonneg w600184 hnn]
  · push Not at w373821
    obtain ⟨w647923, w313712, hs⟩ := w373821
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin k)) (fun j => v818239 (v j.succ) ≤ T)]
    have h1 := w265627 S Δ k E T B w459090 v w961853 w651042 w647923 w313712 hs
    have h2 : ∑ j ∈ (univ : Finset (Fin k)).filter (fun j => ¬ v818239 (v j.succ) ≤ T),
        w022087 S Δ (v j.succ) ≤ ρ / 3 * ∑ j : Fin k, v818239 (v j.succ) / T := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun j _ _ => mul_nonneg w600184 (div_nonneg (w663510 _) hT.le))
      have : 1 < v818239 (v j.succ) / T := (one_lt_div hT).2 (not_le.1 (Finset.mem_filter.1 hj).2)
      calc w022087 S Δ (v j.succ) ≤ ρ / 3 := hρ _
        _ ≤ ρ / 3 * (v818239 (v j.succ) / T) := le_mul_of_one_le_right w600184 this.le
    have hk : 0 ≤ (k : ℝ) * ρ / 3 * ((if w536890 E v then 1 else 0) +
        ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + v818239 (v 0) / T) :=
      mul_nonneg w615223 (by linarith)
    linarith

theorem w312312 {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (Γ : Finset K) (c₀ : K) (k E D R₀ : ℕ) (ρ T B : ℝ)
    (h0 : (0 : K) ∉ Γ) (hc₀ : c₀ ∈ Γ) (w973194 : ∀ c ∈ Γ, ∀ q ∉ S, v121985 q c = v121985 q c₀)
    (hR : R₀ ≤ #Γ) (hR₀ : 1 ≤ R₀)
    (hρ : ρ = (∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K) (hT : 0 < T) (hB : 0 ≤ B)
    (w494155 : ∀ (U : Fin (k + 1) → Finset K) (R : ℕ), 1 ≤ R → (∀ j, R ≤ #(U j)) →
      (#((Fintype.piFinset U).filter fun u => w536890 E u) : ℝ) * R ≤ D * #(Fintype.piFinset U))
    (w459090 : ∀ k' ≤ k, ∀ (s : K) (u : Fin k' → K), s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
      (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
      ¬ w536890 E (fun o : Option (Fin k') => o.elim s u) →
        (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤ B) :
    (k : ℝ) * ((∑ c ∈ Γ, w022087 S Δ (c / c₀)) / #Γ) ≤
      B + k * ρ / 3 * ((D + k) / R₀) + 2 * k * ρ / (3 * T) * ((∑ c ∈ Γ, v818239 (c / c₀)) / #Γ) := by
  have hc0 : c₀ ≠ 0 := fun h => h0 (h ▸ hc₀)
  have w183632 : ∀ c ∈ Γ, c ≠ 0 := fun c hc h => h0 (h ▸ hc)
  set Q := Γ.image (· / c₀) with hQ
  have hinj : Set.InjOn (· / c₀) (Γ : Set K) := fun a _ b _ h => (div_left_inj' hc0).1 h
  have w940895 : #Q = #Γ := Finset.card_image_of_injOn hinj
  have w707410 : ∀ f : K → ℝ, ∑ x ∈ Q, f x = ∑ c ∈ Γ, f (c / c₀) := fun f =>
    Finset.sum_image fun a ha b hb h => hinj ha hb h
  have w307765 : ∀ x ∈ Q, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    exact div_ne_zero (w183632 c hc) hc0
  have w403273 : ∀ x ∈ Q, ∀ q ∉ S, v121985 q x = 0 := by
    intro x hx q hq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    rw [w620740 q (w183632 c hc) hc0, w973194 c hc q hq, sub_self]
  set P := Fintype.piFinset fun _ : Fin (k + 1) => Q with hP
  set N : ℕ := #Γ with w902749
  have hN : 1 ≤ N := hR₀.trans hR
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN
  have w963089 : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have w499421 : (#P : ℝ) = (N : ℝ) ^ (k + 1) := by
    rw [hP, Fintype.card_piFinset]
    simp [w940895]
  have w401770 : 0 ≤ ρ := by
    rw [hρ]
    exact div_nonneg (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (w735406 q))
      (Nat.cast_nonneg _)
  have w600184 : ∀ x, w022087 S Δ x ≤ ρ / 3 := fun x => hρ ▸ w536914 S Δ x
  have w072677 : ∀ (f : K → ℝ) (i : Fin (k + 1)), ∑ v ∈ P, f (v i) = (N : ℝ) ^ k * ∑ c ∈ Γ, f (c / c₀) := by
    intro f i
    rw [hP, Fintype.sum_piFinset_apply, w940895, w707410, nsmul_eq_mul]
    simp
  have w647923 : (#(P.filter fun u => w536890 E u) : ℝ) ≤ D * (N : ℝ) ^ k := by
    have := w494155 (fun _ => Q) N hN (fun _ => w940895.ge)
    rw [← hP, w499421, pow_succ, ← mul_assoc] at this
    exact le_of_mul_le_mul_right this w128625
  have w313712 : ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, div_eq_one_iff_eq hc0] at ha hb
      rw [ha.2, hb.2]
  have w167635 := Finset.sum_le_sum fun v (w573381 : v ∈ P) =>
    w455468 S Δ k E ρ T B w401770 w600184 hT hB w459090 v
      (fun i => w307765 _ (Fintype.mem_piFinset.1 w573381 i)) (fun i => w403273 _ (Fintype.mem_piFinset.1 w573381 i))
  set G := ∑ c ∈ Γ, w022087 S Δ (c / c₀) with hG
  set w357067 := ∑ c ∈ Γ, v818239 (c / c₀) with hHs
  have hL : ∑ v ∈ P, ∑ j : Fin k, w022087 S Δ (v j.succ) = k * ((N : ℝ) ^ k * G) := by
    rw [Finset.sum_comm]
    simp only [w072677, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hG]
  have e1 : ∑ v ∈ P, (if w536890 E v then (1 : ℝ) else 0) = #(P.filter fun u => w536890 E u) := by
    rw [Finset.sum_boole]
  have e2 : ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) =
      k * ((N : ℝ) ^ k * ∑ c ∈ Γ, (if c / c₀ = 1 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => w072677 (fun x => if x = 1 then (1 : ℝ) else 0) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w694113 : ∑ v ∈ P, v818239 (v 0) = (N : ℝ) ^ k * w357067 := w072677 v818239 0
  have w033666 : ∑ v ∈ P, ∑ j : Fin k, v818239 (v j.succ) / T = k * ((N : ℝ) ^ k * w357067) / T := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => w072677 (fun x => v818239 x / T) j.succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_div, ← hHs]
    ring
  have hRs : ∑ v ∈ P, (B + k * ρ / 3 * ((if w536890 E v then 1 else 0) +
      ∑ j : Fin k, (if v j.succ = 1 then 1 else 0) + v818239 (v 0) / T) +
      ρ / 3 * ∑ j : Fin k, v818239 (v j.succ) / T) =
      B * #P + k * ρ / 3 * (∑ v ∈ P, (if w536890 E v then (1 : ℝ) else 0) +
        ∑ v ∈ P, ∑ j : Fin k, (if v j.succ = 1 then (1 : ℝ) else 0) + (∑ v ∈ P, v818239 (v 0)) / T) +
      ρ / 3 * ∑ v ∈ P, ∑ j : Fin k, v818239 (v j.succ) / T := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
    ring
  rw [hL, hRs, e1, e2, w694113, w033666, w499421] at w167635
  have ha : 0 ≤ (k : ℝ) * ρ / 3 := div_nonneg (mul_nonneg (Nat.cast_nonneg k) w401770) (by norm_num)
  have w624311 : 0 < (N : ℝ) ^ k := pow_pos w128625 k
  have w463675 : 0 ≤ w357067 := Finset.sum_nonneg fun c _ => w663510 _
  have hm1 := mul_le_mul_of_nonneg_left w647923 ha
  have w304552 := mul_le_mul_of_nonneg_left w313712 (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) w624311.le))
  have w586911 : (k : ℝ) * G * (N : ℝ) ^ k ≤
      (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * w357067) * (N : ℝ) ^ k := by
    have hT' : k * ρ / 3 * ((N : ℝ) ^ k * w357067 / T) + ρ / 3 * (k * ((N : ℝ) ^ k * w357067) / T) =
        2 * k * ρ / (3 * T) * w357067 * (N : ℝ) ^ k := by
      field_simp
      ring
    have hB' : B * (N : ℝ) ^ (k + 1) = B * N * (N : ℝ) ^ k := by ring
    nlinarith [hm1, w304552, hT', hB']
  have w651658 := le_of_mul_le_mul_right w586911 w624311
  have w732115 : (k : ℝ) * ρ / 3 * ((D + k) / N) ≤ k * ρ / 3 * ((D + k) / R₀) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) w963089 (by exact_mod_cast hR)) ha
  have w157548 : (k : ℝ) * (G / N) ≤ B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (w357067 / N) := by
    rw [← sub_nonneg]
    have : B + k * ρ / 3 * ((D + k) / N) + 2 * k * ρ / (3 * T) * (w357067 / N) - k * (G / N) =
        (B * N + k * ρ / 3 * (D + k) + 2 * k * ρ / (3 * T) * w357067 - k * G) / N := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) w128625.le
  linarith

theorem w979789 {K : Type} [Field K] [NumberField K]
    (cls : Finset (Finset K)) (wt : Finset K → ℝ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Δ : HeightOneSpectrum (𝓞 K) → ℕ) (κ : ℝ) (R₀ : ℕ)
    (w713276 : ∀ Γ ∈ cls, Γ.Nonempty ∧ (0 : K) ∉ Γ)
    (hκ : ∀ q ∈ S, κ ≤ ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
        #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) :
    κ * ((∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K) / 3 ≤
      ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
  have hw : ∀ q, 0 ≤ (Δ q : ℝ) / 3 * w370835 q / finrank ℚ K := fun q =>
    div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have w725415 : ∀ Γ ∈ cls, ∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀) =
      ∑ q ∈ S, (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (p.2 / p.1 - 1)) : ℝ) *
        ((Δ q : ℝ) / 3 * w370835 q / finrank ℚ K) := by
    intro Γ hΓ
    have h0 := (w713276 Γ hΓ).2
    rw [← sum_product' (f := fun c₀ c => w022087 S Δ (c / c₀))]
    simp only [w022087, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    refine filter_congr fun p hp => ?_
    have hp1 : p.1 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hp).1)
    rw [div_eq_one_iff_eq hp1, eq_comm]
  calc κ * ((∑ q ∈ S, (Δ q : ℝ) * w370835 q) / finrank ℚ K) / 3
      = ∑ q ∈ S, κ * ((Δ q : ℝ) / 3 * w370835 q / finrank ℚ K) := by
        rw [sum_div, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q ∈ S, (∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ *
          #((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * v121985 q (p.2 / p.1 - 1)) / (#Γ : ℝ) ^ 2) *
          ((Δ q : ℝ) / 3 * w370835 q / finrank ℚ K) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (hκ q hq) (hw q)
    _ = ∑ Γ ∈ cls with R₀ ≤ #Γ, wt Γ * (∑ c₀ ∈ Γ, ∑ c ∈ Γ, w022087 S Δ (c / c₀)) / (#Γ : ℝ) ^ 2 := by
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun Γ hΓ => ?_
        rw [w725415 Γ (mem_filter.1 hΓ).1, mul_sum, sum_div]
        exact sum_congr rfl fun q _ => by ring

end w387988.w898504.w413035
