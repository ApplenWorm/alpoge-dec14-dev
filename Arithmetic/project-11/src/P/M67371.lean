import P.M05615
import P.M51915
import P.M86572
import P.M28137
import P.M67784
import P.M58801
import P.M08473

open scoped BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

private theorem w509001 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem w354739 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem w720822 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (w846084.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [w846084.w146618, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring

private theorem w198637 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

section w199037
variable (p : ℕ) (hn : 0 < n)

private abbrev w859581 : (w443265 ι φ s →₀ ℕ) →+ v174850 (fun _ : w443265 ι φ s => n) :=
  w846084.up (w846084.v906890 (dep := fun _ : w443265 ι φ s => n) fun _ => hn)
    fun _ => p ^ (n - 1)

private theorem w744804 (K : Type) [Field K] (l : w443265 ι φ s) :
    w199037 p (fun _ : w443265 ι φ s => n) K (X l) =
      X (w846084.v906890 (dep := fun _ : w443265 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [w199037, aeval_X]
  simp only [w317477, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl

private theorem w792849 (K : Type) [Field K] {α : Type} (S : Finset α)
    (m : α → w443265 ι φ s →₀ ℕ) (c : α → ℤ) :
    w199037 p (fun _ : w443265 ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (w859581 p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => w846084.w120083 (w744804 p hn K) _ _

private theorem w551945 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → w443265 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]

private theorem w387595 (τ : ι → ℝ) (a : ι →₀ ℕ) :
    w223043 p n k τ (w859581 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (w445442 n k τ) a := by
  rw [w223043, w720822, w509001, ← w354739]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [w846084.v906890, pow_zero, mul_one]
  rfl

end w199037

section homogenize
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (hn : 0 < n) (τ : ι → ℝ)

omit [Fact p.Prime] in
private theorem w762614 (N : ℕ) (m : v174850 (fun _ : w443265 ι φ s => n)) (c : K) :
    w746791 p K n k hn τ N (monomial m c) =
      monomial (m + Finsupp.single (w727109 n hn) (N - w223043 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [w746791, hc]
  · simp [w746791, support_monomial, hc]

private theorem w305600 (N : ℕ) {α : Type} (S : Finset α)
    (F : α → v129527 K (fun _ : w443265 ι φ s => n)) :
    w746791 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, w746791 p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (w505019 (hn := hn) (τ := τ) N)) F S

private theorem w698003 {B : v129527 K (fun _ : w443265 ι φ s => n)} {E : ℕ}
    (hB : B ∈ w271546 p _ K (w629505 n k τ) E) (m : ℕ) :
    w746791 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) =
      w746791 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, w783712, pow_zero]
  | succ m ih =>
    have w536209 := (w638860 _ _).1
      (by simpa only [← Nat.cast_mul] using w539713 hB m)
    rw [pow_succ, pow_succ, ← ih, ← w009251 w536209 ((w638860 _ _).1 hB)]
    congr 1
    ring

variable (p)

private theorem w962297 (U : MvPolynomial ι ℤ) :
    w746791 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * w940087 (w445442 n k τ) U)
        (w199037 p _ (w080701.w702044 p)
          (map (Int.castRingHom _) (rename (Sum.inl : ι → w443265 ι φ s) U))) =
      w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) (v089293 (s := s) (φ := φ)
        (w445442 n k τ) (w940087 (w445442 n k τ) U) U)) := by
  rw [w551945, v089293, w792849 p hn, w792849 p hn, w305600]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w762614, w387595, map_add, w846084.w146618,
    ← mul_tsub]
  rfl

include hn in
private theorem w968457 (U : MvPolynomial ι ℤ) :
    w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → w443265 ι φ s) U)) ∈
      w603586 p (w080701.w702044 p) n k τ (p ^ (n - 1) * w940087 (w445442 n k τ) U) := by
  rw [w551945, w792849 p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change w223043 p n k τ _ ≤ _
  rw [w387595]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)

include hn in
private theorem w387198 {d : ℕ} (V : MvPolynomial (w443265 ι φ s) ℤ)
    (hV : V.totalDegree ≤ d) :
    w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) V) ∈
      w271546 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) 1 d := by
  have h := w792849 p hn (w080701.w702044 p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change v957260 p 1 _ ≤ (d : ℝ)
  rw [w846084.w465123 (fun _ => hn)]
  have h1 : Finsupp.weight (fun _ => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1

end homogenize

private theorem w863354 {c G U : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc : c = (n + 1) * k ^ 2) (hU : U ≤ c * k) :
    G * U + c * k + n * k ≤ w108639 n k ∧ G * k + 2 * G + n * k ≤ w108639 n k := by
  have hE : w108639 n k = 12 * (c * k ^ 3) := by rw [w108639, w283026, hc]; ring
  have w053627 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have w809222 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have w009678 : k ^ 2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1 : G * U ≤ c * k ^ 3 :=
    calc G * U ≤ k * (c * k) := Nat.mul_le_mul hG hU
      _ = c * k ^ 2 := by ring
      _ ≤ c * k ^ 3 := Nat.mul_le_mul_left _ w809222
  have e2 : c * k ≤ c * k ^ 3 := Nat.mul_le_mul_left _ (w053627.trans w809222)
  have w694113 : k ^ 2 ≤ c * k ^ 3 := w009678.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have w033666 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have w574061 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem w505362 (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} (p : ℕ) [Fact p.Prime]
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) {j : ℕ} (hj : j < s) (f : φ)
    (hu : (u j f).totalDegree ≤ k) (hg : g j f ≤ k) {A : v129527 (w080701.w702044 p) fun _ : ι => n}
    (hA : A ∈ w271546 p _ (w080701.w702044 p) 1 k) :
    w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (w848890 p n u g j f * A) ∈
        w271546 p _ (w080701.w702044 p) (w629505 n k τ) (w108639 n k) ∧
      w460771 p (w080701.w702044 p) n k hn τ (w108639 n k)
          (w824519 (s := s) p (w080701.w702044 p) n k τ (w848890 p n u g j f * A)) ∈
        (Submodule.span _ {w305621 (s := s) p n g j f} ⊔
            w439130.w783971 p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ
                u)) *
          w271546 p _ (w080701.w702044 p) 1 (2 * (w108639 n k : ℝ)) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩ : ∃ c, c = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have hw : ∀ l, w445442 n k τ l ≤ c := fun l => by
    rw [w445442, Nat.ceil_le, hc, w283026]
    push_cast
    nlinarith [(hτ l).2, (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2)]
  set w := w445442 n k τ
  set U := w940087 w (u j f)
  set G := g j f
  have hU : U ≤ c * k := Finset.sup_le fun a ha => by
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c * 1) a :=
          w198637 (fun l => by rw [mul_one]; exact hw l) a
      _ = c * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := w354739 c _ a
      _ ≤ c * k := Nat.mul_le_mul_left _ h1
  obtain ⟨w367122, w206054⟩ := w863354 hk hnk hg hc hU
  have hGU : G * U ≤ w108639 n k := by omega
  have w088162 : A ∈ w271546 p _ (w080701.w702044 p) (fun l => (w l : ℝ)) ((c : ℝ) * k) := by
    refine w360855.w333856 (ω' := fun _ => (c : ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (w606670.2 fun a ha => ?_)
    rw [w360855.w840648]
    exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, w050923⟩ := w401167 (s := s) (φ := φ) k τ hn hA w088162
  set Φ := w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ A
  set B := w199037 p _ (w080701.w702044 p)
    (map (Int.castRingHom _) (rename (Sum.inl : ι → w443265 ι φ s) (u j f)))
  have hφ : w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (w848890 p n u g j f * A) =
      B ^ G * Φ := by
    simp only [w848890, map_mul, map_pow, w084693, B, Φ, G]
  have w573568 := w968457 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (w638860 _ _).2 w573568
  have w467462 : (G : ℝ) * U + c * k + n * k ≤ w108639 n k := by exact_mod_cast w367122
  have w532320 : (0 : ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 (w539713 hB G) hφA)
    linarith
  have hΦ : Φ ∈ w271546 p _ (w080701.w702044 p) (w629505 n k τ)
      ((w108639 n k - G * U : ℕ) : ℝ) := by
    refine w360855.w333856 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have w489823 : B ^ G ∈ w603586 p (w080701.w702044 p) n k τ (p ^ (n - 1) * (G * U)) :=
    (w638860 _ _).1 (by simpa only [← Nat.cast_mul] using w539713 hB G)
  have hsplit := w009251 (hn := hn) w489823 ((w638860 _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, w460771, hsplit, w698003 hn τ hB, w962297 p hn τ]
  have w157548 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]
  have hH := w663775 (k := k) (hn := hn) (τ := τ)
    (N := p ^ (n - 1) * (w108639 n k - G * U)) w050923
  rw [w157548] at hH
  have hY := w663775 (k := k) (hn := hn) (τ := τ) (N := p ^ (n - 1) * U)
    (w387198 p hn (rename (Sum.inl : ι → w443265 ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [w157548, w962297 p hn τ] at hY
  have hX : ∀ l : w443265 ι φ s, w199037 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) (X l) ∈
      w271546 p (fun _ : w443265 ι φ s => n) (w080701.w702044 p) 1 1 := fun l => by
    simpa using w387198 p hn (X l) (totalDegree_X l).le
  have hrel := w962051 (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [w731629 hn τ ρ u p] at hrel
  have w712491 : w290052 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      v089293 (s := s) (φ := φ) w U (u j f) -
        X (w829441 ⟨j, hj⟩ f 0) * X (w829441 ⟨j, hj⟩ f 1) := rfl
  rw [w712491] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have w225198 : w305621 (s := s) p n g j f =
      w199037 p _ (w080701.w702044 p) (X (w829441 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ G := by
    simp only [w305621, w495231, hj, ↓reduceDIte, map_X, G]
  rw [w225198]
  generalize w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _)
    (v089293 (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize w746791 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * (w108639 n k - G * U))
    Φ = H at hH ⊢
  have w573381 := hX (w829441 ⟨j, hj⟩ f 0)
  have he := hX (w829441 ⟨j, hj⟩ f 1)
  generalize w199037 p _ (w080701.w702044 p) (X (w829441 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at w573381 hrel ⊢
  generalize w199037 p _ (w080701.w702044 p) (X (w829441 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D : ℝ := k + U + 2
  have w227441 : Y ∈ w271546 p _ (w080701.w702044 p) 1 D := w360855.w333856 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have w490546 : v * e ∈ w271546 p _ (w080701.w702044 p) 1 D := w360855.w333856 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg : (0 : ℝ) ≤ U)])
    (w294710 w573381 he)
  have hQ : ∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i) ∈
      w271546 p _ (w080701.w702044 p) 1 (G * D) := by
    refine Submodule.sum_mem _ fun i hi => w360855.w333856 (fun _ => le_rfl) ?_
      (w294710 (w539713 w227441 i) (w539713 w490546 _))
    have hi' : i + (G - 1 - i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq : Y ^ G * H = v ^ G * (e ^ G * H) +
      (Y - v * e) * ((∑ i ∈ Finset.range G, Y ^ i * (v * e) ^ (G - 1 - i)) * H) := by
    linear_combination (-H) * geom_sum₂_mul Y (v * e) G
  have hcs : ((w108639 n k - G * U : ℕ) : ℝ) = w108639 n k - (G : ℝ) * U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have w377409 : (G : ℝ) * k + 2 * G + n * k ≤ w108639 n k := by exact_mod_cast w206054
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 (w539713 he _) hH)
    nlinarith [(G.cast_nonneg : (0 : ℝ) ≤ G), (U.cast_nonneg : (0 : ℝ) ≤ U)]
  · refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 hQ hH)
    simp only [D]
    linarith

end w403962.w089526
