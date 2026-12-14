import P.M37040
import P.M61570

noncomputable section
namespace w439130.w660845
open w357961.w560388.w846893 MvPolynomial
open w357961.w560388.w846893.w270500 (w405203 w023259 w682818 w772912)
open w357961.w080701 (w702044)
open D (w184290 w025609 w500991 w333856 w579604 w923681 w792403 w627239 w652207 w434257
  w446118 w711903 w140926 w634881)

namespace v983624
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ} {R : Type} [CommRing R]

def w876048 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    w300491 p (Fin 2) (v129527 K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (w317477 p w184290 K) (MvPolynomial.map (σ i) (ρ q))

def w863718 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) :
    w300491 p (Fin 2 × Fin d) (v129527 K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => w317477 p (w025609 d) K (l, q.2)) (ρ q.1)

theorem w085001 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) :
    w300491.map (w500991 K i : v129527 K w184290 →+* v129527 K (w025609 d)) (w876048 σ ρ i) = fun j => w863718 σ ρ (j, i) := by
  funext j
  simp only [w300491.map, w876048, w863718]
  rw [eval₂_comp_left, eval₂_map, w446118]
  congr 1
  funext l
  exact w023259 (φ := fun l : Fin 5 => (l, i)) (w103486 := w184290) (dep := w025609 d) (fun _ => rfl) l

theorem w676920 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (w783971 p K 2 k (w876048 σ ρ i)).map (w500991 K i).toLinearMap ≤ w783971 p K 2 k' (w863718 σ ρ) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (w405203 (fun j : Fin 2 => (j, i)) (w103486 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨w434257 (ω := 1) _ _ hA'.1, w682818 (ω := 1) _ (w333856 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [w968919, w085001]
  exact (DFunLike.congr_fun (w652207 (w103486 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (w863718 σ ρ)) A).symm

theorem w798563 (σ : Fin d → (R →+* WittVector p K)) (ρ : Fin 2 → MvPolynomial (Fin 5) R)
    (n k w117922 : ℕ) (hk : w117922 ≤ k) (i : Fin d) {P : v129527 K w184290}
    (hP : P ∈ (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ ρ i)) *
      w271546 p w184290 K 1 w117922) :
    w500991 K i P ∈ Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} * w271546 p (w025609 d) K 1 w117922 ⊔
      w783971 p K 2 k (w863718 σ ρ) * w271546 p (w025609 d) K 1 w117922 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ ρ i) ≤
      (Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} ⊔ w783971 p K 2 k (w863718 σ ρ)).comap
        (w500991 K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, w634881]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (w676920 σ ρ i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 w117922 (w876048 σ ρ i)) *
      w271546 p w184290 K 1 w117922 ≤ ((Submodule.span K {w199037 p (w025609 d) K (X (0, i)) ^ (n + 1)} ⊔
        w783971 p K 2 k (w863718 σ ρ)) * w271546 p (w025609 d) K 1 w117922).comap (w500991 K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v w573381 => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (w140926 (ω := 1) i w573381)
  exact h2 hP

end v983624
open v983624

theorem w115655 {d k p n c : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (w702044 p))) (ρ : Fin 2 → MvPolynomial (Fin 5) R) (z : Fin 5 → R) (ω : Fin 5 → ℝ)
    {w796490 : ℝ} (hτ : 0 ≤ w796490) (w967363 : n + 1 ≤ c) (hk : 2 * d * c ≤ k)
    (hP : ∀ i, ∃ P : v129527 (w702044 p) w184290, P ∈ w271546 p w184290 (w702044 p) 1 c ∧ P ∈ w271546 p w184290 (w702044 p) ω n ∧
      P ∈ (Submodule.span (w702044 p) {w199037 p w184290 (w702044 p) (X 0) ^ (n + 1)} ⊔ w783971 p (w702044 p) 2 c (w876048 σ ρ i)) *
        w271546 p w184290 (w702044 p) 1 c ∧
      ev (w702044 p) w184290 (fun l => σ i (z l)) P ≠ 0) :
    ∃ w161820 ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (w702044 p) 2 k (w863718 σ ρ)
        (fun q => w796490 * ω q.1) (fun _ => d * n * w796490) (fun _ _ => (∏ i, w199037 p _ _ (X ((0 : Fin 5), i))) ^ (n + 1)) 1,
      ev (w702044 p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) w161820 ≠ 0 := by
  classical
  choose P hP1 hP2 w169846 w368823 using hP
  have w311751 : (d : ℝ) * c ≤ k := by
    have : d * c ≤ k := (Nat.mul_le_mul_right c (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have w817030 : (d : ℝ) * (2 * c) ≤ k := by
    have : d * (2 * c) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, w500991 (w702044 p) i (P i), ?_, ?_⟩
  · have w795580 : ∏ i, w500991 (w702044 p) i (P i) ∈ w271546 p (w025609 d) (w702044 p) 1 k := by
      refine w333856 (w923681 _ _ (fun _ => (c : ℝ)) fun i _ => w140926 (ω := 1) i (hP1 i)) ?_
      simpa using w311751
    have hwt : ∏ i, w500991 (w702044 p) i (P i) ∈
        w271546 p (w025609 d) (w702044 p) (fun q => w796490 * ω q.1) (d * n * w796490) := by
      refine w333856 (w923681 _ _ (fun _ => w796490 * (n : ℝ)) fun i _ =>
        w140926 (ω := fun q => w796490 * ω q.1) i (w792403 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have w137697 : ∏ i, w500991 (w702044 p) i (P i) ∈
        (Submodule.span (w702044 p) {(∏ i : Fin d, w199037 p (w025609 d) (w702044 p) (X (0, i))) ^ (n + 1)} ⊔
          w783971 p (w702044 p) 2 k (w863718 σ ρ)) * w271546 p (w025609 d) (w702044 p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (w702044 p) {w199037 p (w025609 d) (w702044 p) (X (0, i)) ^ (n + 1)} ≤
          w271546 p (w025609 d) (w702044 p) 1 ((n + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : w199037 p (w025609 d) (w702044 p) (X (0, i)) ∈ w271546 p (w025609 d) (w702044 p) 1 ((1 : ℕ) : ℝ) :=
          w270500.w123060 (w952297 (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using w539713 hx (n + 1)
      have hy := fun i : Fin d => w798563 σ ρ n k c
        ((Nat.le_mul_of_pos_left c (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (w169846 i)
      have hc : ∀ i : Fin d, w500991 (w702044 p) i (P i) ∈ w271546 p (w025609 d) (w702044 p) 1 (c : ℝ) :=
        fun i => w140926 (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
      have w195375 : ((n + 1 : ℕ) : ℝ) + c ≤ 2 * c := by
        have : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast w967363
        linarith
      have key := (w627239 _ _ _ w195375 (by linarith : (c : ℝ) ≤ 2 * c)
        (by linarith : (c : ℝ) ≤ 2 * c) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (w579604 w311751 w573381))
        (Submodule.mul_le.2 fun u hu v w573381 => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (w579604 w817030 w573381))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w795580, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => w137697⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [w711903]; exact w368823 i


theorem w080230 : w765238 := by
  intro a N R S _ _ φ G m0 q
  have key : w857822 a N (G.map (Polynomial.mapRingHom φ)) = MvPolynomial.map φ (w857822 a N G) := by
    unfold w857822
    rw [Polynomial.sum_eq_of_subset (p := G.map (Polynomial.mapRingHom φ)) _ (fun _ => by simp)
      (Polynomial.support_map_subset _ _), Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.sum_eq_of_subset (p := (G.coeff i).map φ) _ (fun _ => by simp) (Polynomial.support_map_subset _ _),
      Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  fin_cases q
  · simp only [w687699, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [key, map_rename]
  · simp [w687699]

end w439130.w660845
