module
public import P.M85490

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Finset Matrix

theorem w453008 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

theorem w139633 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have w578199 : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp w578199
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have w715860 : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [w453008, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [w715860]))

theorem w708133 {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m w815056
    induction m, w815056 using Nat.le_induction with
    | base => intro _; simp
    | succ m w815056 ih =>
      intro hmn
      have hm : m < n := by omega
      have w220495 : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => w220495 i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ w815056
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)

theorem w635485 : w914830 := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  have w424931 := fun S hS => w139633 M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (w424931 S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dif_pos hS]
    exact (w424931 S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have w935519 : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases w713276 : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ w713276).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at w713276
        rw [w713276] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have w016222 : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have w713276 : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, w935519]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (w713276 j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    w016222 (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [w935519, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have w908846 : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [w935519]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (w713276 j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact w708133 (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => w908846 j' t (fun i hi => ht i (by omega))) j hkj

end w439130.v447140.v804606
