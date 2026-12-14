import P.M04338
import P.M22549

section

noncomputable section
namespace w403962.w820376.w057328
open w357961.w560388.w846893 MvPolynomial Finset

private theorem w837501 (d a c : ℕ) (Γ : Fin d → ℕ) :
    (1 + 4 * ∑ i, (a + Γ i + d * Γ i)) * c ≤ (d + a + c + ∑ i, Γ i + 2) ^ 4 := by
  have hS : ∑ i, (a + Γ i + d * Γ i) = d * a + (d + 1) * ∑ i, Γ i := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
    ring
  rw [hS]
  generalize ∑ i, Γ i = s
  obtain ⟨b, hb⟩ : ∃ b, b = d + a + c + s := ⟨_, rfl⟩
  rw [← hb]
  calc (1 + 4 * (d * a + (d + 1) * s)) * c ≤ (1 + 4 * (b * b + (b + 1) * b)) * b := by
        gcongr <;> omega
    _ ≤ (b + 2) ^ 4 := by
      have h4 : (1 + 4 * (b * b + (b + 1) * b)) * b + (b ^ 4 + 20 * b ^ 2 + 31 * b + 16) =
          (b + 2) ^ 4 := by ring
      omega

theorem w973225 : w003258.w627133 fun b => (b + 2) ^ 4 := by
  intro d a c Γ
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + Γ i + d * Γ i)) * c, w837501 d a c Γ, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg w264725 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + Γ i + d * Γ i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : w759676.w330045 K n ι, y ∈ w271546 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ w271546 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → w759676.w330045 K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + Γ i) * ∏ i' ∈ univ.erase i, w i' ^ Γ i else h i ^ a :=
    ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have w520554 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ d * Γ i := fun i => by
    calc ∑ _i' ∈ univ.erase i, Γ i * 1 ≤ ∑ _i' : Fin d, Γ i * 1 :=
          sum_le_sum_of_subset (erase_subset _ _)
      _ = d * Γ i := by simp
  have w012153 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ Γ i ∈
      w271546 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, Γ i * 1) * c : ℕ) : ℝ) := fun i =>
    w487073.v801307.w058366 _ (fun i' => w i' ^ Γ i) (fun _ => Γ i * 1)
      fun i' _ => w487073.v801307.w063315 (u _ (w264725 i').2.2.2.1) (Γ i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ w271546 p (fun _ : ι => n) K 1 (((a + Γ i + d * Γ i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact w487073.v801307.w667025
        (w487073.v801307.w738152 (w487073.v801307.w063315 (u _ (w264725 i).2.1) (a + Γ
            i)) (w012153 i))
        (Nat.add_le_add (Nat.mul_one _).le (w520554 i))
    · exact w487073.v801307.w667025 (w487073.v801307.w063315 (u _ (w264725 i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + Γ i + d * Γ i ≤ S := fun i => by
    rw [hS]
    exact single_le_sum (f := fun i => a + Γ i + d * Γ i) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have w944894 : ∑ i ∈ univ.erase j, (a + Γ i + d * Γ i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have w637631 : ∀ j' : ℕ, F j' ∈ w271546 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    fun j' => by
    rw [hF, hS]
    exact w487073.v801307.w738152 (u _ hg) (w487073.v801307.w058366 univ _ _
        fun i _ => hfac j' i)
  refine ⟨w487073.v801307.w667025 (w637631 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + Γ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ Γ j := ⟨_, rfl⟩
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
  have w476156 : (∏ i, w i) ^ Γ j = w j ^ Γ j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ Γ j) (mem_univ j)]
  have w465604 : R ∈ w271546 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact w487073.v801307.w667025
      (w487073.v801307.w738152 (u _ hg) (w487073.v801307.w058366 _ _ _
          fun i _ => hfac j i)) (by omega)
  have w939007 : W ∈ w271546 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]
    exact w487073.v801307.w667025 (w012153 j) ((w520554 j).trans (le_trans (Nat.le_add_left _ _)
        (he j)))
  have hxm : x ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (w487073.v801307.w738152 (u _ (w264725 j).2.2.1) (u _ (w264725 j).1))
      (w487073.v801307.w738152 (u _ (w264725 j).2.2.2.1) (u _ (w264725 j).2.2.2.2.1))
  have w790653 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have w600426 : (∏ i, w i) ^ Γ j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have w806241 : ℓ j - x ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (w264725 j).2.2.2.2.2))
  have w736504 : R * h j ^ a ∈ T := by
    rw [← w504469]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have w969259 := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [w738640]; linear_combination (-(R * W)) * w969259
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul w806241 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        w271546 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have w999028 := mem_range.1 hi
      exact w487073.v801307.w667025
        (w487073.v801307.w738152 (w487073.v801307.w063315 (u _ (w264725 j).2.1) i)
            (w487073.v801307.w063315 hxm _))
        (by omega)
    exact w487073.v801307.w667025 (w487073.v801307.w738152
        (w487073.v801307.w738152 w465604 w939007) hsum) (by omega)
  · rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) *
        ((N.choose m : ℕ) : w759676.w330045 K n ι)) =
        N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by
        rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      w487073.v801307.w738152 (u _ (w264725 j).2.2.2.1) (u _ (w264725 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul w736504 ?_
      exact w487073.v801307.w667025 (w487073.v801307.w738152
          (w487073.v801307.w738152 (w487073.v801307.w738152 w939007
        (w487073.v801307.w063315 (u _ (w264725 j).2.2.1) _)) (w487073.v801307.w063315 (u
            _ (w264725 j).1) r))
        (w487073.v801307.w063315 hwv _)) (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = Γ j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (Γ j + s)) =
        (w j ^ Γ j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (Γ j + s)) by ring, ← w476156]
      refine Submodule.mul_mem_mul w600426 ?_
      have w125360 : t j * h j ∈ w271546 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        w487073.v801307.w738152 (u _ (w264725 j).2.2.1) (u _ (w264725 j).1)
      exact w487073.v801307.w667025 (w487073.v801307.w738152
          (w487073.v801307.w738152 (w487073.v801307.w738152 w465604
        (w487073.v801307.w063315 w125360 m)) (w487073.v801307.w063315 (u _ (w264725
            j).2.2.2.1) s))
        (w487073.v801307.w063315 (u _ (w264725 j).2.2.2.2.1) _)) (by omega)

private theorem w781640 (A b e : ℕ) (he : e ≤ 100) : (b + 2) ^ e ≤ w522146 A b := by
  unfold w522146
  have w715732 : 100 ≤ (A + 10) ^ 2 := by
    simpa using Nat.pow_le_pow_left (show 10 ≤ A + 10 by omega) 2
  calc (b + 2) ^ e ≤ (A + b + 2) ^ e := Nat.pow_le_pow_left (by omega) e
    _ ≤ (A + b + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (he.trans w715732)

private theorem w718078 {A : ℕ} {G G' : ℕ → ℕ} (h : v155653 A G G') (b e : ℕ) (he : e ≤ 100) :
    (b + 2) ^ e ≤ G' b := by
  obtain ⟨⟨hmono, w350180⟩, w571671⟩ := h
  have hb : b ≤ G b := by
    have := (w781640 A b 1 (by norm_num)).trans (w350180 b)
    rw [pow_one] at this
    omega
  calc (b + 2) ^ e ≤ G^[1] b := (w781640 A b e he).trans (w350180 b)
    _ ≤ G^[9] b := hmono.monotone_iterate_of_le_map hb (by norm_num)
    _ ≤ G' b := w571671 b

theorem w698171 {A : ℕ} {G G' : ℕ → ℕ} (h : v155653 A G G')
    (d N n k a a' κ E : ℕ) :
    d * (E + E * N + κ * a') ≤ G' (d + N + n + k + a + a' + κ + E) := by
  set S := d + N + n + k + a + a' + κ + E
  refine le_trans ?_ (w718078 h S 5 (by norm_num))
  have hd : d ≤ S + 2 := by omega
  have hN : N ≤ S + 2 := by omega
  have hκ : κ ≤ S + 2 := by omega
  have ha' : a' ≤ S + 2 := by omega
  have hE : E ≤ S + 2 := by omega
  calc d * (E + E * N + κ * a')
      ≤ (S + 2) * ((S + 2) + (S + 2) * (S + 2) + (S + 2) * (S + 2)) := by gcongr
    _ ≤ (S + 2) ^ 5 := by ring_nf; omega

theorem w043394 {A : ℕ} {G G' : ℕ → ℕ} (h : v155653 A G G')
    (d N n k a a' κ E s w040448 : ℕ) (w352744 : w040448 ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4) :
    1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) + w040448 ≤ G' (d + N + n + k + a + a' + κ + E + s) := by
  set T := d + N + n + k + a + a' + κ + E + s
  refine le_trans ?_ (w718078 h T 21 (by norm_num))
  have hd : d ≤ T + 2 := by omega
  have hN : N ≤ T + 2 := by omega
  have hn : n ≤ T + 2 := by omega
  have hk : k ≤ T + 2 := by omega
  have ha : a ≤ T + 2 := by omega
  have ha' : a' ≤ T + 2 := by omega
  have hκ : κ ≤ T + 2 := by omega
  have hE : E ≤ T + 2 := by omega
  have hs : s ≤ T + 2 := by omega
  have hY : d + a' + (d * (E + E * N) + κ + 1) + s + 2 ≤ 4 * (T + 2) ^ 3 := by
    calc d + a' + (d * (E + E * N) + κ + 1) + s + 2
        ≤ (T + 2) + (T + 2) + ((T + 2) * ((T + 2) + (T + 2) * (T + 2)) + (T + 2) + 1) +
          (T + 2) + 2 := by gcongr
      _ ≤ 4 * (T + 2) ^ 3 := by ring_nf; omega
  have w026999 : w040448 ≤ (4 * (T + 2) ^ 3) ^ 4 := w352744.trans (Nat.pow_le_pow_left hY 4)
  have w220781 : 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
      d * (k + (E * N + κ * a' + k) + E) ≤ 25 * (T + 2) ^ 3 := by
    calc 1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
          d * (k + (E * N + κ * a' + k) + E)
        ≤ 1 + (T + 2) * ((T + 2) + (T + 2)) + (2 * (T + 2) * ((T + 2) + 1) + (T + 2) + (T + 2) +
          (T + 2) + (T + 2) * ((T + 2) + (T + 2) + 1)) + (T + 2) * ((T + 2) +
          ((T + 2) * (T + 2) + (T + 2) * (T + 2) + (T + 2)) + (T + 2)) := by gcongr
      _ ≤ 25 * (T + 2) ^ 3 := by ring_nf; omega
  obtain ⟨B, hB⟩ : ∃ B, B = T + 2 := ⟨_, rfl⟩
  rw [← hB] at w026999 w220781 ⊢
  have w347809 : 2 ≤ B := by omega
  have h3 : B ^ 3 ≤ B ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w004267 : 2 ^ 9 ≤ B ^ 9 := Nat.pow_le_pow_left w347809 9
  calc _ ≤ (4 * B ^ 3) ^ 4 + 25 * B ^ 3 := by omega
    _ = 256 * B ^ 12 + 25 * B ^ 3 := by ring
    _ ≤ 2 ^ 9 * B ^ 12 := by norm_num; omega
    _ ≤ B ^ 9 * B ^ 12 := Nat.mul_le_mul_right _ w004267
    _ = B ^ 21 := by ring

end w403962.w820376.w057328
