module
public import P.M41089

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 Finset

namespace w569964
variable {F : Type} [Field F]

lemma w645148 {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g g' : ℕ} {H H' : ℝ} (hf : v208099 F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    v208099 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, w259668, w318764, w081617, he⟩ := hf
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w318764 i j).trans hH, fun j => (w081617 j).trans hH, he⟩

lemma w587752 {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K} {P : F[X][X]} {y : K} {g : ℕ} {H H' : ℝ} (hS : v686540 𝓑 P y g H)
    (hH : H ≤ H') : v686540 𝓑 P y g H' where
  w482450 := hS.w482450
  model := hS.model
  degree := hS.degree
  height_le := hS.height_le.trans hH
  smooth := hS.smooth
  integral := hS.integral
  integral_inv := hS.integral_inv
  card_le := hS.card_le
  w119525 := hS.w119525
  basis := fun l => ⟨w645148 (hS.basis l).1 le_rfl hH, w645148 (hS.basis l).2 le_rfl hH⟩
  table := fun l l' a j => (hS.table l l' a j).trans hH

lemma w858580 (w : AbsoluteValue F ℝ) (N : ℕ) : 1 ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)

lemma v939105 {L : Type} [Field L] (z : v294081 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  have hab : a * b ∈ z.A := z.A.mul_mem ha hb
  simp only [v294081.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_mul]; rfl

lemma v834441 {L : Type} [Field L] (z : v294081 L F) (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {a b : L}
    (ha : a ∈ z.A) (hb : b ∈ z.A) (w055743 : z.val b ≠ 0) : z.val (a / b) = z.val a / z.val b := by
  have w521748 : b⁻¹ ∈ z.A := hinv b hb w055743
  have hb1 : z.val b * z.val b⁻¹ = 1 := by
    have w713276 : b ≠ 0 := by
      rintro rfl; apply w055743; simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    rw [← v939105 z hb w521748, mul_inv_cancel₀ w713276]
    simp only [v294081.val, z.A.one_mem, ↓reduceDIte]
    exact map_one z.φ
  rw [div_eq_mul_inv, v939105 z ha w521748, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hb1]

lemma w899763 {M A : Type} [Fintype M] [DecidableEq M] [Fintype A] (μ : M → ℝ)
    (j : A → M) (e : A → ℕ) (m : ℕ) (i₀ : M) :
    ∏ i, μ i ^ ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (∏ b, μ (j b) ^ e b) * μ i₀ ^ m := by
  have key : ∀ i, ((∑ b, e b • Pi.single (j b) (1 : ℤ) + m • Pi.single i₀ 1 : M → ℤ) i) =
      (((∑ b, if i = j b then e b else 0) + (if i = i₀ then m else 0) : ℕ) : ℤ) := by
    intro i; simp [Pi.single_apply, Finset.sum_apply]
  simp_rw [key, zpow_natCast, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [pow_ite]

lemma v443223 {M : Type} [Fintype M] [DecidableEq M] (μ : M → ℝ) (i : M) :
    ∏ x, μ x ^ ((Pi.single i 1 : M → ℤ) x) = μ i := by
  rw [Fintype.prod_eq_single i fun x hx => by simp [hx]]
  simp

lemma w800599 (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w) {d N : ℕ} (hd : d ∣ N)
    (hN : w (N : F) = 1) : w (d : F) = 1 := by
  obtain ⟨r, rfl⟩ := hd
  have h1 : w (d : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (r : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h3 : w (d : F) * w (r : F) = 1 := by rw [← map_mul, ← Nat.cast_mul, hN]
  nlinarith [w.nonneg (d : F), w.nonneg (r : F)]

lemma w692326 {ν a b : ℝ} (hν : 1 ≤ ν) (hab : a ≤ b) : ν ^ a ≤ ν ^ b :=
  Real.rpow_le_rpow_of_exponent_le hν hab

lemma w764734 {A : Type} (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {w810378 : MvPolynomial A F} {d : ℕ} (hH : w810378.IsHomogeneous d) (hc : ∀ β, w (w810378.coeff β) ≤ 1)
    {v : A → F} {μ : ℝ} (hμ : 0 ≤ μ) (w573381 : ∀ a, w (v a) ≤ μ) : w (MvPolynomial.aeval v w810378) ≤ μ ^ d := by
  have he : MvPolynomial.aeval v w810378 = MvPolynomial.eval v w810378 := rfl
  rw [he, MvPolynomial.eval_eq]
  rcases w810378.support.eq_empty_or_nonempty with h0 | w713276
  · rw [h0, Finset.sum_empty, map_zero]; positivity
  refine (hna.apply_sum_le_sup w713276).trans (Finset.sup'_le _ _ fun β hβ => ?_)
  have w795580 : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [map_mul, map_prod]
  calc w (w810378.coeff β) * ∏ i ∈ β.support, w (v i ^ β i)
      ≤ 1 * ∏ i ∈ β.support, μ ^ β i := by
        refine mul_le_mul (hc β) ?_ (Finset.prod_nonneg fun i _ => w.nonneg _) zero_le_one
        gcongr with i hi
        rw [map_pow]; exact pow_le_pow_left₀ (w.nonneg _) (w573381 i) _
    _ = μ ^ d := by rw [one_mul, Finset.prod_pow_eq_pow_sum, w795580]

lemma w931382 {R A J : Type} [CommRing R] [Fintype J] [DecidableEq J] (u : J → A → R)
    (H : MvPolynomial A R) {d : ℕ} (hH : H.IsHomogeneous d) :
    (w578634 u H).support.card ≤ (d + 1) ^ Fintype.card J := by
  classical
  have hh : (w578634 u H).IsHomogeneous (1 * d) :=
    hH.aeval _ fun a =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rw [one_mul] at hh
  have hle : ∀ β ∈ (w578634 u H).support, ∀ j, β j ≤ d := by
    intro β hβ j
    have w795580 : ∑ i ∈ β.support, β i = d := by
      have := hh (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases hj : j ∈ β.support
    · rw [← w795580]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    · rw [Finsupp.notMem_support_iff.1 hj]; exact Nat.zero_le _
  let f : (J →₀ ℕ) → J → Fin (d + 1) := fun β j => ⟨min (β j) d, by omega⟩
  have hinj : Set.InjOn f (w578634 u H).support := by
    intro β hβ β' hβ' he
    ext j
    have := congr_arg (fun g => (g j : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ j), min_eq_left (hle β' hβ' j)] at this
  calc (w578634 u H).support.card ≤ (Finset.univ : Finset (J → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card J := by simp
namespace w677972
variable {F J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (ψ : J → ℝ)

def w073684 (p : MvPolynomial J F) : Prop := ∀ β : J →₀ ℕ, w (p.coeff β) ≤ ∏ j, ψ j ^ β j

variable {w ψ}

lemma w810422 (hψ : ∀ j, 0 ≤ ψ j) : w073684 w ψ 0 := fun β => by
  have h0 : (0 : MvPolynomial J F).coeff β = 0 := by simp
  rw [h0, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma w130411 (hψ : ∀ j, 0 ≤ ψ j) {c : F} (hc : w c ≤ 1) : w073684 w ψ (MvPolynomial.C c) := fun β => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hc
  · rw [map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

lemma w129098 (hna : IsNonarchimedean w) {p q : MvPolynomial J F} (hp : w073684 w ψ p) (hq : w073684 w ψ q) :
    w073684 w ψ (p + q) := fun β => by
  have hs : (p + q).coeff β = p.coeff β + q.coeff β := by simp
  rw [hs]
  exact (hna _ _).trans (max_le (hp β) (hq β))

lemma w267958 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p q : MvPolynomial J F} (hp : w073684 w ψ p)
    (hq : w073684 w ψ q) : w073684 w ψ (p * q) := fun β => by
  classical
  rw [MvPolynomial.coeff_mul]
  have w713276 : (Finset.HasAntidiagonal.antidiagonal β).Nonempty := ⟨(0, β), by simp⟩
  refine (hna.apply_sum_le_sup w713276).trans (Finset.sup'_le _ _ fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul]
  calc w (p.coeff x.1) * w (q.coeff x.2) ≤ (∏ j, ψ j ^ x.1 j) * ∏ j, ψ j ^ x.2 j :=
        mul_le_mul (hp _) (hq _) (w.nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _)
    _ = ∏ j, ψ j ^ β j := by
        rw [← Finset.prod_mul_distrib, ← hx]
        exact Finset.prod_congr rfl fun j _ => by rw [Finsupp.add_apply, pow_add]

lemma w876668 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, w073684 w ψ (f i)) : w073684 w ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w810422 hψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w129098 hna (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma w788416 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {p : MvPolynomial J F} (hp : w073684 w ψ p)
    (n : ℕ) : w073684 w ψ (p ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← MvPolynomial.C_1]; exact w130411 hψ (by simp)
  | succ n ih => rw [pow_succ]; exact w267958 hna hψ ih hp

lemma w108552 (hna : IsNonarchimedean w) (hψ : ∀ j, 0 ≤ ψ j) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial J F) (hf : ∀ i ∈ s, w073684 w ψ (f i)) : w073684 w ψ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← MvPolynomial.C_1]; exact w130411 hψ (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact w267958 hna hψ (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma w479923 [DecidableEq J] (hψ : ∀ j, 0 ≤ ψ j) {c : F} (j : J) (hc : w c ≤ ψ j) :
    w073684 w ψ (MvPolynomial.C c * MvPolynomial.X j) := fun β => by
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [mul_one, Fintype.prod_eq_single j fun i hi => by simp [Ne.symm hi]]
    simpa using hc
  · rw [mul_zero, map_zero]; exact Finset.prod_nonneg fun j _ => pow_nonneg (hψ j) _

end w677972

open w677972 in
lemma w497890 {F A J : Type} [Field F] [Fintype J] (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    (H : MvPolynomial A F) (hc : ∀ β, w (H.coeff β) ≤ 1) (u : J → A → F) (ψ : J → ℝ) (hψ : ∀ j, 0 ≤ ψ j)
    (hu : ∀ j a, w (u j a) ≤ ψ j) : ∀ β : J →₀ ℕ, w ((w578634 u H).coeff β) ≤ ∏ j, ψ j ^ β j := by
  classical
  have hf : ∀ a, w073684 w ψ (∑ j, MvPolynomial.C (u j a) * MvPolynomial.X j) := fun a =>
    w876668 hna hψ _ _ fun j _ => w479923 hψ j (hu j a)
  have key : w073684 w ψ (w578634 u H) := by
    unfold w578634
    rw [MvPolynomial.as_sum H, map_sum]
    refine w876668 hna hψ _ _ fun β _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine w267958 hna hψ ?_ (w108552 hna hψ _ _ fun a _ => w788416 hna hψ (hf a) _)
    rw [MvPolynomial.algebraMap_eq]
    exact w130411 hψ (hc β)
  exact key


lemma w948720 {L A : Type} [Field L] (z : v294081 L F) {H : MvPolynomial A L} {d : ℕ}
    (hH : H.IsHomogeneous d) : (w953457 z H).IsHomogeneous d := by
  classical
  unfold w953457
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ => ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact hH (MvPolynomial.mem_support_iff.1 hβ)

lemma w129722 {M : Type} [DecidableEq M] (β : M →₀ ℕ) :
    (β.sum fun i k => k • (Pi.single i (1 : ℤ) : M → ℤ)) = fun i => (β i : ℤ) := by
  funext i
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · simp [Finsupp.notMem_support_iff.1 h]

lemma w500588 (hPG : w777889) (w919633 : w554170) (w497603 : w189488)
    (hPow : w816828) (w707638 : w759989) (w094850 : w444302) (w762939 : w855826) (G : ℕ → ℕ)
    (hG : Monotone G) {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
    (q : 𝓑.v185394 → v566686 F K) (w369169 : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (w488112 : v294081 w369169.L F) (Γ : Finset K)
    (g k' D₀ D₁ : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → v566686 F K) (k D L : ℕ)
        (S : v100803 F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → w231818 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.v185394, ∀ β : M →₀ ℕ,
            (w578634 (fun i a => v080867 (x i) (𝓑.s a)) (w953457 w488112 (w470916 w369169 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (w341762 : G (g + k') ≤ D₀) (w643511 : 1 ≤ D₀)
    (M' : Type) [Fintype M'] [DecidableEq M'] [Nonempty M'] (x' : M' → v566686 F K)
    (hM' : Fintype.card M' ≤ g) (hst : ∀ i, ∀ f ∈ (x' i).1, 𝓑.D f ∈ (x' i).1) (w : AbsoluteValue F ℝ)
    (μ : M' → ℝ) (ν θ : ℝ) (hμ : ∀ i, 0 < μ i) (hν : 1 ≤ ν) (hθ : 1 ≤ θ)
    (w258792 : IsNonarchimedean w ∨ 2 ≤ θ) (w671225 : ∀ j : ℕ, j ≤ 4 * D₁ → w (j : F)⁻¹ ≤ θ)
    (w236920 : ∀ i, ∀ f ∈ Γ, f ∈ (x' i).1 ∧ w (v080867 (x' i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
      v080867 (x' i) (𝓑.D^[m] f) ≠ 0 ∧
        w (v080867 (x' i) (𝓑.D^[m + 1] f) / v080867 (x' i) (𝓑.D^[m] f)) ≤ μ i)
    (hdiff : ∀ i (c : F), (∃ l ≠ i, c = v080867 (x' l) 𝓑.t) ∨ (∃ j, c = v080867 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.v185394, c = (e : ℕ)) → v080867 (x' i) 𝓑.t ≠ c ∧ w (v080867 (x' i) 𝓑.t - c)⁻¹ ≤ μ i) :
    ∃ S : v100803 F M' (4 * D₁), (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) ∧
      ∀ H ∈ w877423 w369169 w488112 D₀ D₁, ∀ β : M' →₀ ℕ,
        (w578634 (fun i a => v080867 (x' i) (𝓑.s a)) H).coeff β ∈ S.V (β.sum fun i k => k • Pi.single i 1)
          ((D₁.factorial ^ 2 : ℕ) / (k' + 1)) (D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)) := by
  classical
  obtain ⟨S, hS⟩ := hPG F M' (4 * D₁) w μ ν θ hμ hν hθ w258792 w671225
  have hT : w231818 𝓑 q x' Γ S :=
    w919633 w497603 F K 𝓑 q M' x' Γ (4 * D₁) S w μ ν θ hμ hν hθ hS hst w236920 hdiff
  refine ⟨S, hS, fun H hH β => ?_⟩
  obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hH
  obtain ⟨he, hD⟩ := Finset.mem_product.1 hp
  have w681963 : e ≤ Fintype.card 𝓑.v185394 := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  obtain ⟨hD0, hD1⟩ := Finset.mem_Icc.1 hD
  have w348293 : 1 ≤ D := w643511.trans hD0
  have w725063 : (w953457 w488112 (w470916 w369169 e D)).IsHomogeneous (D ^ 2) :=
    w948720 w488112 ((w762939 F K 𝓑 Empty w369169).2 e D).1
  have hc := hΓ M' x' k' D (4 * D₁) S hM' hst (w341762.trans hD0) (by omega) hT e w681963
  have hsupp : (w578634 (fun i a => v080867 (x' i) (𝓑.s a)) (w953457 w488112 (w470916 w369169 e D))).support.card ≤
      2 ^ ((D ^ 2 + 1) * Fintype.card M') := by
    calc _ ≤ (D ^ 2 + 1) ^ Fintype.card M' := w931382 _ _ w725063
      _ ≤ (2 ^ (D ^ 2 + 1)) ^ Fintype.card M' := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  have hmem := hPow w707638 w094850 F M' M' 𝓑.v185394 (4 * D₁) S (fun i => Pi.single i 1)
    (fun i a => v080867 (x' i) (𝓑.s a)) (w953457 w488112 (w470916 w369169 e D)) ((D : ℝ) ^ 2 / (k' + 1)) (G (g + D))
    ((D ^ 2 + 1) * Fintype.card M') (D₁.factorial ^ 2 / D ^ 2) hsupp
    (fun β => by simpa only [w129722] using hc β) β
  have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial w348293 hD1) 2
  refine S.mono _ _ _ _ _ (le_of_eq ?_) ?_ hmem
  · have e1 : ((D₁.factorial ^ 2 / D ^ 2 : ℕ) : ℝ) * (D : ℝ) ^ 2 = ((D₁.factorial ^ 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← e1]; ring
  · refine Nat.mul_le_mul (Nat.div_le_self _ _) (add_le_add (hG (by omega)) (Nat.mul_le_mul ?_ hM'))
    exact Nat.add_le_add_right (Nat.pow_le_pow_left hD1 2) 1

lemma w471029 {M B : Type} [DecidableEq M] (β : M ⊕ B →₀ ℕ) (i : M) :
    (β.sum fun j k => k • (Sum.elim (fun i => (Pi.single i (1 : ℤ) : M → ℤ)) (fun _ => 0) j)) i =
      (β (Sum.inl i) : ℤ) := by
  classical
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · rintro (i' | b) _ w713276
    · have : i ≠ i' := fun h => w713276 (by rw [h])
      simp [Pi.single_apply, this]
    · simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

lemma w253270 (hPG : w777889) (w189319 : w177554) (w919633 : w554170)
    (w497603 : w189488) (hPow : w816828) (w707638 : w759989) (w094850 : w444302) (w762939 : w855826)
    (w241891 : w458684) (G : ℕ → ℕ) (hG : Monotone G) (w655704 : w462909 G)
    {K : Type} [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K) (y : K) (H : ℝ)
    (q : 𝓑.v185394 → v566686 F K) (w369169 : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (w488112 : v294081 w369169.L F) (Γ : Finset K)
    (g k k' D₀ D₁ g'' w900349 : ℕ)
    (hΓ : ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → v566686 F K) (k D L : ℕ)
        (S : v100803 F M L), Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D →
          4 * D ≤ L → w231818 𝓑 q x Γ S → ∀ e ≤ Fintype.card 𝓑.v185394, ∀ β : M →₀ ℕ,
            (w578634 (fun i a => v080867 (x i) (𝓑.s a)) (w953457 w488112 (w470916 w369169 e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D)))
    (w341762 : G (g + k') ≤ D₀) (w643511 : 1 ≤ D₀) (hk' : (k' : ℝ) + 1 = 2 ^ Fintype.card 𝓑.v185394 * ((k : ℝ) + 1))
    (w384468 : w528823 ⊥ (D₁.factorial ^ 2) (w877423 w369169 w488112 D₀ D₁))
    (hg1 : D₁.factorial ^ 2 + (w877423 w369169 w488112 D₀ D₁).card + Fintype.card 𝓑.v185394 ≤ g'')
    (hg2 : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ g'') (w160814 : G g'' ≤ w900349)
    (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)
    (hM : Fintype.card M ≤ g) (hMg : Fintype.card M + Fintype.card 𝓑.v185394 ≤ g'')
    (x : M → v566686 F K) (z : v294081 P.L F) (hx : ∀ i, w712604 𝓑 y H (x i)) (hz : w112320 P z (Sum.elim q x))
    (hsx : ∀ i a, 𝓑.s a ∈ (x i).1) (w557112 : (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0) :
    ∃ (c : 𝓑.v185394 → F) (m : 𝓑.v185394 → ℕ) (e : 𝓑.v185394 → 𝓑.v185394 → ℕ),
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.v185394 * m a) ∧
      ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ), (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
        (∀ ν : ℝ, 1 ≤ ν →
          (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (v080867 (x i) f) ≤ ν ∧ ∀ m < 4 * D₁, 𝓑.D^[m] f ≠ 0 →
            v080867 (x i) (𝓑.D^[m] f) ≠ 0 ∧
              w (v080867 (x i) (𝓑.D^[m + 1] f) / v080867 (x i) (𝓑.D^[m] f)) ≤ μ i) →
          (∀ i (c : F), (∃ l ≠ i, c = v080867 (x l) 𝓑.t) ∨ (∃ j, c = v080867 (q j) 𝓑.t) ∨
            (∃ e ≤ Fintype.card 𝓑.v185394, c = (e : ℕ)) →
              v080867 (x i) 𝓑.t ≠ c ∧ w (v080867 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
          ∀ a i, w (c a * z.val (w495069 P j a i) ^ m a) ≤
            max 1 (w ((2 ^ w900349 * (4 * D₁).factorial ^ w900349 : ℕ) : F)) *
              max 1 (w ((2 ^ w900349 * (4 * D₁).factorial ^ w900349 : ℕ) : F)⁻¹) *
              ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)))) ∧
        (IsNonarchimedean w →
          (∀ e' ≤ Fintype.card 𝓑.v185394, ∀ D β, D ≤ D₁ → w ((w953457 w488112 (w470916 w369169 e' D)).coeff β) ≤ 1) →
          (∀ i a, w (z.val (v821038 P (.inr i) a)) ≤ μ i) →
          ∀ a b, w (c a * z.val (w006719 P j a b) ^ m a) ≤ ∏ b', μ (j b') ^ e a b') := by
  classical
  obtain ⟨v, w573381, hvc, w920957⟩ := w241891 w497603 F K 𝓑 y H q M P j x z hx hz w557112
  have hn : 0 < D₁.factorial ^ 2 := by positivity
  choose c m e hc hm he hE using fun a =>
    w655704 F 𝓑.v185394 (D₁.factorial ^ 2) g'' (w877423 w369169 w488112 D₀ D₁) v a hn w384468 hg1
  refine ⟨c, m, e, fun a => ⟨hc a, hm a, he a⟩, fun w μ hw hμ => ⟨fun ν hν w236920 hdiff a i => ?_,
    fun hna hint w619250 a b => ?_⟩⟩
  · obtain ⟨θ, w663229, w258792, w671225, w567970⟩ := w189319 F w (4 * D₁) w900349 hw
    obtain ⟨S, hS, hSc⟩ := w500588 hPG w919633 w497603 hPow w707638 w094850 w762939 G hG 𝓑 q w369169 w488112 Γ g k' D₀ D₁ hΓ
      w341762 w643511 M x hM (fun i => (hx i).1) w μ ν θ hμ hν w663229 w258792 w671225 w236920 hdiff
    have w128125 : ((D₁.factorial ^ 2 : ℕ) : ℝ) / (k' + 1) =
        1 / ((k' : ℝ) + 1) * ((D₁.factorial ^ 2 : ℕ) : ℝ) := by ring
    have h := hE a M M (4 * D₁) S (fun i => Pi.single i 1) (fun i a => v080867 (x i) (𝓑.s a)) j
      (1 / ((k' : ℝ) + 1)) (by positivity) (by omega) (fun b => (w573381 b).symm)
      (fun w810378 w244673 β => S.mono _ _ _ _ _ (le_of_eq w128125) hg2 (hSc w810378 w244673 β)) i
    rw [hS, w899763] at h
    have hν' : (2 : ℝ) ^ Fintype.card 𝓑.v185394 * (1 / ((k' : ℝ) + 1)) * (m a : ℝ) =
        (m a : ℝ) / (k + 1) := by
      rw [hk']; field_simp
    rw [hν'] at h
    rw [(w920957 a i).2]
    have w425588 : θ ^ G g'' ≤ max 1 (w ((2 ^ w900349 * (4 * D₁).factorial ^ w900349 : ℕ) : F)) *
        max 1 (w ((2 ^ w900349 * (4 * D₁).factorial ^ w900349 : ℕ) : F)⁻¹) :=
      (pow_le_pow_right₀ w663229 w160814).trans w567970
    have hX : 0 ≤ (∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1)) := by
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun b _ => pow_nonneg (hμ _).le _)
        (pow_nonneg (hμ i).le _)) (Real.rpow_nonneg (by linarith) _)
    refine h.trans ?_
    rw [mul_assoc (θ ^ G g'')]
    exact mul_le_mul_of_nonneg_right w425588 hX
  · obtain ⟨S₀, w209012⟩ := hPG F M 0 w μ 1 1 hμ le_rfl le_rfl (Or.inl hna) (fun j hj => by
      rw [Nat.le_zero.1 hj]; simp)
    let wt : M ⊕ 𝓑.v185394 → M → ℤ := Sum.elim (fun i => Pi.single i 1) (fun _ => 0)
    let u : M ⊕ 𝓑.v185394 → 𝓑.v185394 → F := Sum.elim (fun i a => v080867 (x i) (𝓑.s a)) (fun b => Pi.single b 1)
    have w019473 : ∀ i a, w (v080867 (x i) (𝓑.s a)) ≤ μ i := fun i a => by
      have h2 : z.val (v821038 P (.inr i) a) = v080867 (x i) (𝓑.s a) := (hz.mem (.inr i) _ (hsx i a)).2
      rw [← h2]; exact w619250 i a
    have w329695 : ∀ w810378 ∈ w877423 w369169 w488112 D₀ D₁, ∀ β, w (w810378.coeff β) ≤ 1 := by
      intro w810378 w244673 β
      obtain ⟨⟨e', D⟩, hp, rfl⟩ := Finset.mem_image.1 w244673
      obtain ⟨w681963, hD⟩ := Finset.mem_product.1 hp
      have hb : w677972.w073684 w (fun _ : 𝓑.v185394 => (1 : ℝ)) (w953457 w488112 (w470916 w369169 e' D)) := fun β => by
        simpa using hint e' (Nat.lt_succ_iff.1 (Finset.mem_range.1 w681963)) D β (Finset.mem_Icc.1 hD).2
      simpa using w677972.w788416 hna (fun _ => zero_le_one) hb _ β
    have hψ : ∀ j : M ⊕ 𝓑.v185394, 0 ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b)
      · exact (hμ i).le
      · exact zero_le_one
    have hu : ∀ j a, w (u j a) ≤ Sum.elim μ (fun _ => (1 : ℝ)) j := by
      rintro (i | b) a'
      · exact w019473 i a'
      · simp only [u, Sum.elim_inr, Pi.single_apply]
        split_ifs <;> simp
    have h := hE a M (M ⊕ 𝓑.v185394) 0 S₀ wt u (Sum.inl ∘ j) 0 le_rfl
      (by rw [Fintype.card_sum]; exact hMg) (fun b => by simp [u, w573381 b])
      (fun w810378 w244673 β => by
        rw [w209012]
        have hb := w497890 w hna w810378 (w329695 w810378 w244673) u _ hψ hu β
        rw [Fintype.prod_sum_type] at hb
        simp only [Sum.elim_inl, Sum.elim_inr, one_pow, Finset.prod_const_one, mul_one] at hb
        simp only [one_pow, one_mul, Real.one_rpow, mul_one]
        refine hb.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
        rw [w471029, zpow_natCast])
      (Sum.inr b)
    rw [w209012] at h
    have hw : (∑ b', e a b' • wt ((Sum.inl ∘ j) b') + m a • wt (Sum.inr b)) =
        ∑ b', e a b' • Pi.single (j b') (1 : ℤ) + 0 • Pi.single (j b) (1 : ℤ) := by
      simp [wt]
    have w108786 : u (Sum.inr b) = Pi.single b 1 := rfl
    rw [hw, w899763, w108786] at h
    rw [(hvc a b).2]
    simpa using h

end w569964
end w387988.w897473
