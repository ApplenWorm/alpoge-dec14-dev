import Mathlib
import P.M36557
import P.M39928

set_option autoImplicit false
noncomputable section
namespace w581521.w632733
open Matrix MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473 w831040 w043453 w747304 w751762 w895720

section
variable (D : w063846)

theorem w843380 (c : ℂ) : D.w750543 (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem w106664 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem w161498 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem w792931 {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f) (hg : D.w750543 g) : D.w750543 (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem w750425 (M k : ℕ) : D.w387038 M k (fun _ => 0) :=
  ⟨⟨w843380 D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem w118421 {M k : ℕ} {f g : w295602 D.n ℝ → ℂ} (hf : D.w387038 M k f) (hg : D.w387038 M k g) :
    D.w387038 M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨w106664 D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have w522939 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') w522939).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem w415934 {M k : ℕ} {f : w295602 D.n ℝ → ℂ} (c : ℂ) (hf : D.w387038 M k f) :
    D.w387038 M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨w792931 D (w843380 D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem w691882 {M k k' : ℕ} {f g : w295602 D.n ℝ → ℂ} (hf : D.w387038 M k f) (hg : D.w387038 M k' g) :
    D.w387038 M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨w792931 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem w985451 {M k : ℕ} {f g : w295602 D.n ℝ → ℂ} (hf : D.w387038 M k f) (hg : D.w387038 M k g) :
    D.w387038 M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact w118421 hf (w415934 (-1) hg)

theorem w977278 {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → w295602 D.n ℝ → ℂ) (hf : ∀ i, D.w387038 M k (f i)) :
    D.w387038 M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w750425 (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact w118421 (hf i) ih

theorem w862352 {M k r : ℕ} {u : w295602 D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.w387038 M k (u · l)) (x : Fin r → ℂ) :
    D.w387038 M k (fun y => x ⬝ᵥ u y) := by
  show D.w387038 M k (fun y => ∑ l, x l * u y l)
  exact w977278 Finset.univ (fun l y => x l * u y l) (fun l => w415934 (x l) (hu l))
end

theorem w834485 {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem w983991 (D : w063846) {n : ℕ} (H V : w295602 D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.w750543 (H · j))
    (hV : ∀ j, D.w750543 (V · j)) (w713276 : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : w295602 D.n ℝ → ℂ, D.w750543 ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ w607904 using hH
  choose χ hχ w698214 using hV
  replace w607904 : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := w607904
  replace w698214 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := w698214
  let Φ : w295602 D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← w607904 _ y hy, ← w698214 _ y hy]
    exact w834485 (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact w713276 y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← w607904 j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z w512847 w796781
      obtain ⟨y', hy', rfl⟩ := w796781
      have w112884 : H y' j₀ ≠ 0 := by rw [w607904 j₀ y' hy']; exact w512847
      rw [key y' hy' j₀ w112884, div_eq_mul_inv, w607904 j₀ y' hy', w698214 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, w607904 j₀ y hy, w698214 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem w453214 (n₀ N w082077 Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : w082077 ≤ n₀)
    (w953645 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ w082077) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w915672 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w944431 : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast w953645) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have w618193 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ w082077 := by exact_mod_cast hr'
  have w928179 : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ w082077 := h1
      _ ≤ T * T ^ N ^ 2 * T ^ w082077 := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (Nat.pow_le_pow_left hN 2)) w404670)
            (pow_le_pow_right₀ w857782 hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn w928179 (by positivity) w404670
      _ = T ^ e := by rw [he]; ring
  have w706548 : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ w857782 (by rw [he]; omega)
  have w401770 : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have w216720 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have w373315 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) w373315
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem w994465 : w683553 := by
  intro w019052 n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ w547519 w953645 hE k r' n u h g k' S B hB0 hS hu hli hg w922449 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : v426578 D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (w019052 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ v426578 D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have w295084 : ∀ j, D.w387038 M k' (g · j) := fun j => (hg j).1
  choose w141433 w824370 using fun j => (hg j).2
  let H : w295602 D.n ℝ → Fin n → ℂ := fun y j => w141433 j ⬝ᵥ u y
  have w368621 : ∀ j, D.w387038 M k (H · j) := fun j => w862352 hu (w141433 j)
  have w386711 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => w824370 j y hy
  have w613953 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => w386711 y hy ▸ (w922449 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (w922449 y hy).2
    exact ⟨t, fun i => by rw [ht, w386711 y hy]; rfl⟩
  have w905690 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, w134706 B (t * u y l) := fun y => (hH y y.2).1.2
  have w111155 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, w134706 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (w249835.v665726 : w134706 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose w592866 w371177 w905690 using w905690
  choose tg w489076 w111155 using w111155
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (w592866 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (w592866 p.1 * u p.1 q.2)
  have w184270 : ∀ p q, w134706 (B + B) (R p q) := by
    intro p q
    show w134706 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (w592866 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (w592866 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact w249835.v665726
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact w249835.mul (w111155 _ _) (w905690 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using w249835.w524161 (w249835.mul (w111155 p.1 p.2.2) (w905690 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact w249835.v665726
  let V : ((Fin n × Fin r') → ℂ) → w295602 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have w233471 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * w592866 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => w141433 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [w233471]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * w592866 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have w477261 := w249835.w579332 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) w184270 hrank x₀ hx₀
  obtain ⟨v, ⟨w910205, w483633⟩, y₂, hy₂, j₂, w879684⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, w134706 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v w573381 => show v ∈ Z from hc v w573381) w477261
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact w613953 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have w478351 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := w910205 (⟨y, hy⟩, i, j)
      rw [w233471] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (w489076 ⟨y, hy⟩ hg0) (w371177 ⟨y, hy⟩))
      · exact h4
  have w176635 : ∀ j, D.w387038 M k (V v · j) := fun j => w862352 hu (fun l => v (j, l))
  have w522222 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.w387038 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      w985451 (w691882 (w295084 i) (w176635 j)) (w691882 (w295084 j) (w176635 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => w478351 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : w295602 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have w917482 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have w846707 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := w522222 y hy i j
      rw [ht i, ht j] at h5
      have w911673 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 w911673).resolve_left w846707
    have w575453 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [w917482 y hy hgy]; ring
    have w701725 : D.w750543 (fun y => 1 + m y) := w106664 D (w843380 D 1)
      (w161498 D (w792931 D (w368621 i).1.1 (w176635 j).1.1) (w792931 D (w368621 j).1.1 (w176635 i).1.1))
    rcases hE.w978679 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (w295084 l₁) (w295084 l₁) w701725 w575453 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have w694113 : m y₁ = 0 := w917482 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + w694113
  obtain ⟨ψ, hψ, w313463⟩ := w983991 D H (V v) (fun j => (w368621 j).1.1) (fun j => (w176635 j).1.1) w613953
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => w879684 (by rw [w313463 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.w978679 k (V v · j₂) (H · j₂) ψ (w176635 j₂) (w368621 j₂) hψ (fun y hy => w313463 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply w879684
      rw [w313463 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact w249835.mono (w483633 (j, l)) (w453214 n₀ D.n (v426578 D) Δ M k n r' B hB0 w547519 (hde.trans w547519) w953645 hr')
    · intro y hy j
      rw [w824370 j y hy, ← hc y hy]
      exact (w313463 y hy j).symm

end w581521.w632733
