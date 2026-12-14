import P.M70909

noncomputable section

namespace w403962.w487073.v801307

open w357961 w357961.w560388.w846893 MvPolynomial Finset
open w403962.w759676 (w330045)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem w076270 {Q : v129527 K dep} {γ γ' : ℝ} (hQ : Q ∈ w271546 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ w271546 p dep K ω γ' := by
  rw [w271546, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show v957260 p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem w667025 {c m m' : ℕ} {Q : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ w271546 p dep K ω ((m' * c : ℕ) : ℝ) :=
  w076270 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem w738152 {c m m' : ℕ} {Q R : v129527 K dep}
    (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ w271546 p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ w271546 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  w076270 (w294710 hQ hR) (le_of_eq (by push_cast; ring))

theorem w063315 {c m : ℕ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ w271546 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  w076270 (w539713 hQ N) (le_of_eq (by push_cast; ring))

theorem w058366 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → v129527 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ w271546 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ w271546 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact w738152 (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem w497665 (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (w330045 K n ι)) (g : w330045 K n ι)
    (h ℓ t w v : Fin d → w330045 K n ι),
    g ∈ w271546 p _ K 1 c →
    (∀ i, h i ∈ w271546 p _ K 1 c ∧ ℓ i ∈ w271546 p _ K 1 c ∧ t i ∈ w271546 p _ K 1 c ∧ w i ∈ w271546 p _ K 1 c ∧
      v i ∈ w271546 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → w330045 K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ w271546 p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        w271546 p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg w264725 F j
  have hc : ∀ y : w330045 K n ι, y ∈ w271546 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ w271546 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw w573381 hI using w264725
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace w573381 := fun i => hc _ (w573381 i)
  set B : ℕ → Fin d → w330045 K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have w520554 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have w012153 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      w271546 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    w058366 _ _ _ fun i' _ => w063315 (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ w271546 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact w667025 (w738152 (w063315 (hℓ i) (a + G i)) (w012153 i))
        (by have := w520554 i; omega)
    · exact w667025 (w063315 (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have w944894 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨w667025 (w738152 hg (w058366 univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have w068587 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have w504469 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have w738640 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl w068587]; simp [hB]; ring
  have w476156 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have w465604 : R ∈ w271546 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    w667025 (w738152 hg (w058366 _ _ _ fun i _ => hfac j i)) (by omega)
  have w939007 : W ∈ w271546 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    w667025 (w012153 j) (by have := w520554 j; have := he j; omega)
  have w125360 := w738152 (ht j) (hh j)
  have hwv := w738152 (hw j) (w573381 j)
  have hxm : x ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ w125360 hwv
  have w790653 : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have w600426 : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have w806241 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have w736504 : R * h j ^ a ∈ T := w504469 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [w738640]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul w806241 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        w271546 p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => w667025
        (w738152 (w063315 (hℓ j) i) (w063315 hxm _))
        (by have := mem_range.1 hi; omega)
    exact w667025 (w738152 (w738152 w465604 w939007) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : w330045 K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul w736504 <| w667025
      (w738152 (w738152 (w738152 w939007 (w063315 (ht j) _))
        (w063315 (hh j) r)) (w063315 hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← w476156]
    exact Submodule.mul_mem_mul w600426 <| w667025
      (w738152 (w738152 (w738152 w465604 (w063315 w125360 m))
        (w063315 (hw j) s)) (w063315 (w573381 j) _)) (by omega)

end w403962.w487073.v801307
