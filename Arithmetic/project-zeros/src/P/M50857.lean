module
public import P.M21911
public import P.M04793

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w920300.w446138
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w458722 (E : w541013 L) (F : ℕ → w541013.w263970 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : v088177 E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443 then F (min i r) τ (t / E.N₁) else 0
  w438614 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem w895344 (E : w541013 L) (F : ℕ → w541013.w263970 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (w458722 E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443 then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem w337038 (E : w541013 L) (F : ℕ → w541013.w263970 L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (w458722 E F r i τ).φ t = 1 := rfl

theorem w818056 {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have w694113 : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem w751154 (E : w541013 L) (f : w541013.w263970 L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443 then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.w158275 t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.w646443, if k < f τ j then (E.w317654 j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.w477225; omega
  rw [E.w749008, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.w646443) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have w347990 : (E.w317654 j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.v205952 j, (E.g.w158275 t).indicator 1 μ := by
    unfold w541013.w317654
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.w706957 hab) μ
  have hmem : ∀ t, t ∈ E.v205952 j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold w541013.v205952
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact w818056 hN
  have hsub : E.v205952 j ⊆ (Finset.range (E.N₁ * E.w646443)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.w646443 := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [w347990]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.w646443) from fun h => hm h.1)]
    simp

theorem w997654 (E : w541013 L) {m r : ℕ} {F : ℕ → w541013.w263970 L} (hF : E.v524605 m r F) :
    ∃ w501155 : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : w944255 E.g m n w501155 ϑ, ∀ i ≤ n, C.w740982 i = E.v500975 (F i) := by
  classical
  obtain ⟨hF0, hFs, w444788⟩ := hF
  choose! w501155 w403562 w610183 w424931 using hFs
  refine ⟨w501155, fun n ϑ hn w370961 => ?_⟩
  have hN : 0 < E.N₁ := by have := E.w477225; omega
  have w054873 : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.w890138
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.w530073]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.w487912]) (by norm_num)]
      linarith [E.sc.w487912]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := w370961
  refine ⟨{
      S := fun i τ => w458722 E F r i τ
      l := fun i => w403562 i * E.N₁
      Lw := fun _ => E.N₁ - 1
      w514851 := fun _ _ _ => rfl
      w079639 := ?_
      w559472 := ?_
      w599225 := fun _ _ => w054873
      w239707 := ?_
      w875135 := ?_ }, ?_⟩
  · intro i τ t
    simp only [w895344]
    split_ifs
    · exact w444788 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [w895344, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := w610183 i hir
    have hw : (w403562 i * E.N₁ ≤ t ∧ t < w403562 i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = w403562 i ∧ t % E.N₁ < E.N₁ - 1) :=
      w818056 hN
    simp only [w895344, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, w424931 i hir,
      Function.update_self, Function.update_apply, hw]
    clear w424931 w444788 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [w895344, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, w424931 i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [w944255.w740982, v088177.w321324, w541013.v500975, w895344, w337038,
      min_eq_left (show i ≤ r by omega)]
    exact w751154 E (F i) τ k μ

end w920300.w446138

end
