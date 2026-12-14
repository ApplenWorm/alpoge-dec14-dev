module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.V.v801307.v633830
open w357961.w560388.w846893 MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem w076270 {Q : v129527 K dep} {γ γ' : ℝ} (hQ : Q ∈ w271546 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ w271546 p dep K ω γ' := by
  rw [w271546, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show v957260 p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem w667025 {c m m' : ℕ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ w271546 p dep K ω ((m' * c : ℕ) : ℝ) :=
  w076270 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem w738152 {c m m' : ℕ} {Q R : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ w271546 p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ w271546 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  w076270 (w294710 hQ hR) (le_of_eq (by push_cast; ring))

theorem w063315 {c m : ℕ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ w271546 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  w076270 (w539713 hQ N) (le_of_eq (by push_cast; ring))

theorem w058366 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → v129527 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ w271546 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ w271546 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
      simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact w738152 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end w439130.V.v801307.v633830

namespace w439130.V.v801307
open w357961.w560388.w846893 MvPolynomial Finset w439130.w966260.v542217 w439130.V.v801307.v633830

theorem w497665 : w389789 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg w264725 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : w007973 K n ι, y ∈ w271546 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ w271546 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → w007973 K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have w520554 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have w012153 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      w271546 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    w058366 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => w063315 (u _ (w264725 i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ w271546 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact w667025 (w738152 (w063315 (u _ (w264725 i).2.1) (a + G i)) (w012153 i))
        (Nat.add_le_add (Nat.mul_one _).le (w520554 i))
    · exact w667025 (w063315 (u _ (w264725 i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have w944894 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have w637631 : ∀ j' : ℕ, F j' ∈ w271546 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact w738152 (u _ hg) (w058366 univ _ _ fun i _ => hfac j' i)
  refine ⟨w667025 (w637631 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have w913280 : B j j = h j ^ a := by rw [hB]; simp
  have w296010 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have w068587 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have w504469 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w913280, hR]; ring
  have w738640 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), w296010, hR, prod_congr rfl w068587]; ring
  have w476156 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have w465604 : R ∈ w271546 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact w667025 (w738152 (u _ hg) (w058366 _ _ _ fun i _ => hfac j i)) (by omega)
  have w939007 : W ∈ w271546 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact w667025 (w012153 j) ((w520554 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (w738152 (u _ (w264725 j).2.2.1) (u _ (w264725 j).1))
      (w738152 (u _ (w264725 j).2.2.2.1) (u _ (w264725 j).2.2.2.2.1))
  have w790653 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have w600426 : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have w806241 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (w264725 j).2.2.2.2.2))
  have w736504 : R * h j ^ a ∈ T := by rw [← w504469]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have w969259 := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [w738640]; linear_combination (-(R * W)) * w969259
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul w806241 ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        w271546 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have w999028 := mem_range.1 hi
      exact w667025 (w738152 (w063315 (u _ (w264725 j).2.1) i) (w063315 hxm _))
        (by omega)
    exact w667025 (w738152 (w738152 w465604 w939007) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : w007973 K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      w738152 (u _ (w264725 j).2.2.2.1) (u _ (w264725 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul w736504 ?_
      exact w667025 (w738152 (w738152 (w738152 w939007
        (w063315 (u _ (w264725 j).2.2.1) _)) (w063315 (u _ (w264725 j).1) r)) (w063315 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← w476156]
      refine Submodule.mul_mem_mul w600426 ?_
      have w125360 : t j * h j ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        w738152 (u _ (w264725 j).2.2.1) (u _ (w264725 j).1)
      exact w667025 (w738152 (w738152 (w738152 w465604 (w063315 w125360 m))
        (w063315 (u _ (w264725 j).2.2.2.1) s)) (w063315 (u _ (w264725 j).2.2.2.2.1) _))
        (by omega)

end w439130.V.v801307
