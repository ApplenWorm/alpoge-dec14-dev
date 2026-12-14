module
public import P.M46118
public import P.M53642
public import P.M47965

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

private def w270080 (m n D B : ℕ) : ℕ :=
  n.factorial ^ (n + 1) * ((m + 1) * (⌈w283597 B⌉₊ + 1) * (n + 1) * (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1))

private theorem w387510 {m n D B j : ℕ} (hj : j ≤ n + 1) :
    n.factorial ^ j ∣ w270080 m n D B :=
  (pow_dvd_pow _ hj).mul_right _

private theorem w431697 (l : HeightOneSpectrum (𝓞 F)) (q : ℕ) : l.valuation F (q : F) ≤ 1 := by
  simpa using l.valuation_le_one (q : 𝓞 F)

private theorem w964872 (m n D B N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ≤ ((w270080 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) ∧
      (m : ℝ) * ((N₂ : ℝ) * (w283597 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) ≤
        ((w270080 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) := by
  set A : ℝ := max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁))
  set Q : ℕ := n ^ 2 * 2 ^ n * (n * D + 1) + 1
  set R : ℕ := (m + 1) * (⌈w283597 B⌉₊ + 1) * (n + 1) * Q ^ (n + 1)
  have hQ : 1 ≤ Q := Nat.le_add_left _ _
  have hR : Q ^ (n + 1) ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have hRs : R ≤ w270080 m n D B := Nat.le_mul_of_pos_left _ (by positivity)
  have hN₁' : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hA : A ≤ (Q * N₁ : ℕ) := by
    refine max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    simp only [Q]; push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n * (n * D + 1) by positivity]
  have w314142 : Q * N₁ ≤ Q ^ (n + 1) * N₁ ^ (n + 1) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
  have w187120 : Q * N₁ ≤ w270080 m n D B * N₁ ^ (n + 1) * N₂ :=
    (w314142.trans (Nat.mul_le_mul_right _ (hR.trans hRs))).trans (Nat.le_mul_of_pos_right _ hN₂)
  refine ⟨hA.trans (by exact_mod_cast w187120), ?_⟩
  have w841855 : A ^ (n - 1) ≤ (Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hA _).trans ?_
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN₁) (by omega)
  have hν : w283597 B ≤ ⌈w283597 B⌉₊ + 1 := by linarith [Nat.le_ceil (w283597 B)]
  have h0 : 0 ≤ w283597 B := zero_le_one.trans (w571123 B)
  calc (m : ℝ) * (N₂ * (w283597 B * n * A ^ (n - 1)))
      ≤ ((m : ℝ) + 1) * (N₂ * (((⌈w283597 B⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) * ((Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1)))) := by
        gcongr <;> first | assumption | linarith
    _ = (R * N₁ ^ (n + 1) * N₂ : ℕ) := by simp only [R]; push_cast; ring
    _ ≤ (w270080 m n D B * N₁ ^ (n + 1) * N₂ : ℕ) := by gcongr

private theorem w359338 [Finite Φ] {S : w979426 F K Φ} {E : Submodule F K}
    {m n D B k : ℕ} {b : Fin m → K} (hB : n * D ≤ B) (hE : S.w026892 E k n D) (hli : LinearIndependent F b)
    (w477261 : Submodule.span F (Set.range b) = E) {γ : Φ → Fin m → Fin m → ℕ} {I : Φ → Fin m → ℕ}
    {P : Φ → Matrix (Fin m) (Fin m) F} (hγ : ∀ c r, ∑ a, γ c r a < n)
    (hx : ∀ c (x : Fin m → F) a,
      x a = ∑ r, P c a r * (S.frame c).w475886 k b (γ c r) (I c r) (∑ e, x e • b e))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a (j i : ℕ), j < n →
      l.valuation F (N₁ * ((S.frame c).w021049 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ 1)
    (h₁' : ∀ (v : InfinitePlace F) c a (j i : ℕ), j < n →
      v (((S.frame c).w021049 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ N₁)
    (h₂ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a r, l.valuation F (N₂ * P c a r) ≤ 1)
    (h₂' : ∀ (v : InfinitePlace F) c a r, v (P c a r) ≤ N₂) :
    w984183 E (S.v922057 E k) (S.norm B k) (w270080 m n D B * N₁ ^ (n + 1) * N₂) b := by
  have w639603 : ∀ a, b a ∈ E := fun a => w477261 ▸ Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨w870891, w840424⟩ := w964872 m n D B N₁ N₂ hN₁ hN₂
  set M := w270080 m n D B * N₁ ^ (n + 1) * N₂ with hM
  have hball : ∀ l a, ((n.factorial * N₁ : ℕ) : F) • b a ∈ S.v142819 E k l := fun l a =>
    w979426.w112351 hE (w639603 a) fun c j i hj => h₁ l c a j i hj
  obtain ⟨q₁, hq₁⟩ : n.factorial * N₁ ∣ M :=
    (mul_dvd_mul (by simpa using w387510 (m := m) (D := D) (B := B) (j := 1) (by omega))
      (dvd_pow_self N₁ (Nat.succ_ne_zero n))).mul_right _
  obtain ⟨q₂, hq₂⟩ : N₂ * (n.factorial * N₁) ^ (n - 1) ∣ M := by
    rw [mul_pow, mul_comm N₂, hM]
    exact mul_dvd_mul (mul_dvd_mul (w387510 (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl
  have hnorm : ∀ v a, S.norm B k v (b a) ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) := fun v a =>
    w979426.w102767 hE (w639603 a) fun c j i hj => h₁' v c a j i hj
  have w827350 : 0 < w270080 m n D B := by unfold w270080; positivity
  refine ⟨Nat.mul_pos (Nat.mul_pos w827350 (pow_pos hN₁ _)) hN₂, hli, w477261, fun s hs => w979426.w501385 hs, fun a => ?_, fun x hxs a => ?_,
    fun v a => (hnorm v a).trans w870891, fun v x a => ?_⟩
  · refine w979426.v888220.2 fun l => ?_
    have : (M : F) • b a = (q₁ : F) • ((n.factorial * N₁ : ℕ) : F) • b a := by
      rw [smul_smul, hq₁]; push_cast; ring_nf
    rw [this]
    exact w979426.w546049 (w431697 l q₁) (hball l a)
  · have hs := w979426.v888220.1 hxs
    suffices w107972 : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F ((M : F) * x a) ≤ 1 by
      obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ w107972
      exact ⟨z, hz⟩
    intro l
    obtain ⟨c, hc⟩ := S.w749894 l
    have hsum : l.valuation F ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) ≤ 1 := by
      rw [hx c x a, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun r _ => ?_
      have := w979426.w834334 (hball l) hc (hs l) (by positivity) (hγ c r) (I c r)
      calc _ = l.valuation F (N₂ * P c a r) * l.valuation F (((n.factorial * N₁ : ℕ) : F) ^ (n - 1) *
            (S.frame c).w475886 k b (γ c r) (I c r) (∑ e, x e • b e)) := by rw [← map_mul]; ring_nf
        _ ≤ 1 := mul_le_one' (h₂ l c a r) this
    have : (M : F) * x a = q₂ * ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) := by
      rw [hq₂]; push_cast; ring
    rw [this, map_mul]
    exact mul_le_one' (w431697 l q₂) hsum
  · obtain ⟨c, hc⟩ := S.w838483 v
    have w036893 : ∑ i, x i • b i ∈ E := Submodule.sum_mem _ fun i _ => E.smul_mem _ (w639603 i)
    have hns := w979426.v466085 (S := S) (B := B) (k := k) (v := v) (∑ i, x i • b i)
    rw [hx c x a]
    calc v (∑ r, P c a r * _) ≤ ∑ r, v (P c a r * (S.frame c).w475886 k b (γ c r) (I c r) (∑ e, x e • b e)) :=
          v.1.sum_le _ _
      _ ≤ ∑ _r : Fin m, (N₂ : ℝ) * (w283597 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1) *
            S.norm B k v (∑ i, x i • b i)) := Finset.sum_le_sum fun r _ => by
          rw [map_mul]
          exact mul_le_mul (h₂' v c a r) (w979426.w999508 hE hB w639603 (le_max_left _ _) (hnorm v) hc w036893
            (hγ c r) (I c r)) (apply_nonneg _ _) (by positivity)
      _ = m * (N₂ * (w283597 B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) *
            S.norm B k v (∑ i, x i • b i) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M * S.norm B k v (∑ i, x i • b i) := mul_le_mul_of_nonneg_right w840424 hns

theorem w979426.w477614 (Φ : Type) [Finite Φ] (m n D B d : ℕ) (hB : n * D ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (S : w979426 F K Φ) (E : Submodule F K)
      (k : ℕ) (b : Fin m → K) (H : ℝ), finrank ℚ F = d → 0 ≤ H → S.w026892 E k n D → LinearIndependent F b →
      Submodule.span F (Set.range b) = E →
      (∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        ht (((S.frame c).w021049 (∏ a, (S.frame c).triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ M : ℕ, Real.log M ≤ C * (H + 1) ∧ w984183 E (S.v922057 E k) (S.norm B k) M b := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨C₁, hC₁, w721131⟩ := w481119 m
  have hL := Real.log_natCast_nonneg (w270080 m n D B)
  refine ⟨Real.log (w270080 m n D B) +
    (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1) + 1) +
    (d * (Fintype.card (Φ × Fin m × Fin m) + 1) * C₁ + 1), by positivity, ?_⟩
  intro F K _ _ _ _ S E k b H hd hH hE hli w477261 w774704
  have w639603 : ∀ a, b a ∈ E := fun a => w477261 ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, ht (P a r) ≤ C₁ * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).w475886 k b (γ r) (i r) (∑ e, x e • b e) :=
    fun c => w721131 F K (S.frame c) k n D b H hH (hE.degree_le c) hli (fun a => hE.isBounded c _ (w639603 a)) (w774704 c)
  choose γ I P hγ hP hx using hex
  have w462571 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (b a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (b a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have w579418 : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).w021049 ((S.frame c).triv k (b a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (w639603 a)).pow (j + 1)).w336522).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  obtain ⟨N₁, hN₁, w868462, hval₁, w843362⟩ := w393378
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).w021049 ((S.frame q.1).triv k (b q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2) hH fun q => by
    have := w774704 q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rwa [w462571] at this
  obtain ⟨N₂, hN₂, w617001, hval₂, w715178⟩ := w393378
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (by positivity) fun q => hP q.1 q.2.1 q.2.2
  refine ⟨w270080 m n D B * N₁ ^ (n + 1) * N₂, ?_, w359338 hB hE hli w477261 hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => w715178 v (c, a, r)⟩
  · rw [hd] at w868462 w617001
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < w270080 m n D B := by
      exact_mod_cast Nat.mul_pos (by positivity) (by positivity)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left w868462 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg hL hH, (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hH,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))) hH]
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [w579418 c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact w843362 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [w579418 c a j i hj (by omega), map_zero]; positivity

end w439130.w250134
