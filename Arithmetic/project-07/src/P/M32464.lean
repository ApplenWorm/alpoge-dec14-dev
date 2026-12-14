module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

private def w218110 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    w248526 (w008284 y) ≤ w248526 e ∧ w248526 (w008284 (z - y)) ≤ w248526 e}

private theorem w667375 (x : Fin 4 → ℤ) : 0 ≤ w248526 x := by
  unfold w248526 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem w405675 (x : Fin 4 → ℤ) (i : Fin 4) : -w248526 x ≤ x i ∧ x i ≤ w248526 x := by
  have h : x i * x i ≤ w248526 x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (x i)
  have h2 := Int.le_self_sq (-x i)
  constructor <;> nlinarith

private theorem w275781 (x y : Fin 4 → ℤ) :
    w248526 (x - y) + w248526 (x + y) = 2 * w248526 x + 2 * w248526 y := by
  simp only [w248526, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem w909932 {n : ℕ} {x y : Fin 4 → ℤ} (hx : x ∈ w141157 4 n)
    (hy : y ∈ w141157 4 n) : w248526 (x - y) ≤ 4 * n ∧ w248526 (x + y) ≤ 4 * n := by
  have h := w275781 x y
  rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2] at h
  have h1 := w667375 (x - y)
  have h2 := w667375 (x + y)
  constructor <;> linarith

private theorem w088830 (e z : Fin 4 → ℤ) : (w218110 e z).Finite := by
  refine (Fintype.piFinset fun _ => Finset.Icc (-w248526 z) (w248526 z)).finite_toSet.subset ?_
  rintro y ⟨-, -, -, -, hy, -⟩
  have hw : w248526 (fun i => 2 * y i - z i) = w248526 z - 4 * (y ⬝ᵥ (z - y)) := by
    simp only [w248526, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hy, mul_zero, sub_zero] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 := w405675 (fun i => 2 * y i - z i) i
  have h2 := w405675 z i
  rw [hw] at h1
  rw [Finset.mem_Icc]
  constructor <;> omega

private theorem w269309 {C : ℝ → ℝ} (hP : w330378 C) (hL : w815862) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ C ε := by
  have w573381 : (Pi.single 0 1 : Fin 4 → ℤ) ≠ 0 := by simp
  have hv1 : w248526 (Pi.single 0 1 : Fin 4 → ℤ) = 1 := by
    simp [w248526, dotProduct, Fin.sum_univ_four]
  obtain ⟨-, -, hc, -, -, -, hle⟩ := hL 4 (Pi.single 0 1) 0
  have h := hP ε hε 1 (w008284 (Pi.single 0 1)) 0 le_rfl (hc w573381).2 (by rw [← hv1]; exact hle)
    (by simp [w248526])
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
  exact (Nat.cast_nonneg _).trans h

private theorem w893963 {α : Type*} {S : Set α} {K : ℝ} (hK : 0 ≤ K)
    (h : S.Nonempty → (S.ncard : ℝ) ≤ K) : (S.ncard : ℝ) ≤ K := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS, hK]
  · exact h hS

private theorem w306657 {C : ℝ → ℝ} (hP : w330378 C) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} {S : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f S) (e z : Fin 4 → ℤ)
    (he : w013086 e = 1) (w162504 : w248526 e ≤ 4 * n) (hz : w248526 z ≤ 4 * n)
    (hmaps : ∀ p ∈ S, f p ∈ w218110 e z) :
    (S.ncard : ℝ) ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε := by
  have h1 : S.ncard ≤ (w218110 e z).ncard :=
    Set.ncard_le_ncard_of_injOn f hmaps hf (w088830 e z)
  have h2 : ((w218110 e z).ncard : ℝ) ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε :=
    hP ε hε (4 * n) e z (by omega) he (by push_cast; exact w162504) (by push_cast; exact hz)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), ← mul_assoc] at h2
  exact le_trans (by exact_mod_cast h1) h2

private theorem w218508 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : w876987 d n (fun p q r s => R p r s q) a = w876987 d n R a := by
  unfold w876987
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

private theorem w623568 (hO : v099147) (hL : w815862) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ w141157 4 n) (h₂ : x₂ ∈ w141157 4 n) (h₃ : x₃ ∈ w141157 4 n)
    (h₄ : x₄ ∈ w141157 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : w262071 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ w218110 (w008284 (x₁ - x₄)) (x₁ + x₄) := by
  obtain ⟨hu, w573381, hw, hvu, hwu⟩ := hl
  obtain ⟨w802905, w538570, w179563⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hz : x₁ + x₄ - (x₁ + x₂) = x₁ - x₃ := by
    rw [eq_sub_of_add_eq h.symm]; abel
  have d2 := (hL 4 (x₁ - x₄) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₁ - x₄) (x₁ - x₃)).2.2.2.2.2.1
  rw [dotProduct_comm] at w538570 w179563
  rw [w218110, Set.mem_ofPred_eq, hz]
  exact ⟨w573381, hw, (d2.1 w538570).resolve_right hu, (d3.1 w179563).resolve_right hu, w802905, hvu, hwu⟩

private theorem w363227 (hO : v099147) (hL : w815862) {n : ℕ} {x₁ x₂ x₃ x₄ : Fin 4 → ℤ}
    (h₁ : x₁ ∈ w141157 4 n) (h₂ : x₂ ∈ w141157 4 n) (h₃ : x₃ ∈ w141157 4 n)
    (h₄ : x₄ ∈ w141157 4 n) (h : x₁ + x₂ = x₃ + x₄) (hl : w262071 (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) :
    x₁ + x₂ ∈ w218110 (w008284 (x₃ - x₂)) (x₂ + x₃) := by
  obtain ⟨w802905, w538570, w179563⟩ := hO 4 n x₁ x₂ x₃ x₄ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2
    (Finset.mem_filter.1 h₃).2 (Finset.mem_filter.1 h₄).2 h
  have hd : x₁ - x₄ = x₃ - x₂ := sub_eq_sub_iff_add_eq_add.2 h
  rw [hd] at hl w538570 w179563
  obtain ⟨hu, w573381, hw, hvu, hwu⟩ := hl
  have hz : x₂ + x₃ - (x₁ + x₂) = -(x₁ - x₃) := by abel
  have d2 := (hL 4 (x₃ - x₂) (x₁ + x₂)).2.2.2.2.2.1
  have d3 := (hL 4 (x₃ - x₂) (x₁ - x₃)).2.2.2.2.2.1
  have hneg := (hL 4 (x₁ - x₃) 0).2.2.2.2.1
  rw [dotProduct_comm] at w538570 w179563
  rw [w218110, Set.mem_ofPred_eq, hz, dotProduct_neg, dotProduct_neg, neg_eq_zero, neg_eq_zero, hneg]
  exact ⟨w573381, neg_ne_zero.2 hw, (d2.1 w538570).resolve_right hu, (d3.1 w179563).resolve_right hu, w802905, hvu, hwu⟩

theorem w362803 (hS : v516805) (hO : v099147) (hL : w815862) : w834472 := by
  intro C hP ε hε n a hn
  have hK : 0 ≤ C ε * 4 ^ ε * (n : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (w269309 hP hL hε) (by positivity)) (by positivity)
  rw [← w218508]
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    refine w893963 hK fun ⟨_, _, _, _, w308160⟩ => ?_
    refine w306657 hP hε hn (fun w398963 => p + w398963.1) ?_ (w008284 (p - q)) (p + q)
      ((hL 4 (p - q) 0).2.2.1 w308160.1).2
      (((hL 4 (p - q) 0).2.2.2.2.2.2).trans (w909932 hp hq).1) (w909932 hp hq).2 ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨w747348, w583709⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = w747348 := add_left_cancel hab
      subst h1
      exact Prod.ext rfl (add_right_cancel (ha.symm.trans hb))
    · rintro ⟨x₂, x₃⟩ ⟨h₂, h₃, h, hl⟩
      exact w623568 hO hL hp h₂ h₃ hq h hl
  · intro r hr s hs
    refine w893963 hK fun ⟨_, _, _, h0, w308160⟩ => ?_
    have hsr : s - r ≠ 0 := by
      rw [← sub_eq_sub_iff_add_eq_add.2 h0]; exact w308160.1
    refine w306657 hP hε hn (fun w837989 => w837989.1 + r) ?_ (w008284 (s - r)) (r + s)
      ((hL 4 (s - r) 0).2.2.1 hsr).2
      (((hL 4 (s - r) 0).2.2.2.2.2.2).trans (w909932 hs hr).1)
      (by rw [add_comm]; exact (w909932 hs hr).2) ?_
    · rintro ⟨a1, a2⟩ ⟨-, -, ha, -⟩ ⟨w747348, w583709⟩ ⟨-, -, hb, -⟩ hab
      have h1 : a1 = w747348 := add_right_cancel hab
      subst h1
      exact Prod.ext rfl (add_left_cancel (ha.symm.trans hb))
    · rintro ⟨x₁, x₄⟩ ⟨h₁, h₄, h, hl⟩
      exact w363227 hO hL h₁ hr hs h₄ h hl

end w439130.w979832.w483981
