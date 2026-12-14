module
public import P.M94020

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open MvPolynomial NumberField Module w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

namespace w975306

variable {F : Type} [Field F] [NumberField F]

theorem w195207 : w168457 (0 : 𝓞 F) = 0 := by
  simp [w168457, NumberField.house]

theorem w535460 (w727006 : w291650) (n : ℕ) : w168457 (n : 𝓞 F) = v023688 n := by
  simpa using ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem w555382 (w727006 : w291650) : w168457 (1 : 𝓞 F) = 0 := by
  simpa [v023688] using w535460 (F := F) w727006 1

theorem w755273 (w727006 : w291650) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) :
    w168457 (∏ i ∈ s, g i) ≤ ∑ i ∈ s, w168457 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w555382 w727006]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [((w727006 F).2 (g a) (∏ i ∈ s, g i)).1]

theorem w200685 (w727006 : w291650) (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  simpa using w755273 w727006 (Finset.range n) (fun _ => x)

theorem w238956 (w727006 : w291650) {σ : Type} (s : σ →₀ ℕ) (y : σ → 𝓞 F) {B : ℝ}
    (hB : ∀ j, w168457 (y j) ≤ B) : w168457 (s.prod fun j m => y j ^ m) ≤ Finsupp.degree s * B := by
  rw [Finsupp.prod, Finsupp.degree_apply, Nat.cast_sum, Finset.sum_mul]
  exact (w755273 w727006 _ _).trans (Finset.sum_le_sum fun j _ =>
    (w200685 w727006 _ _).trans (mul_le_mul_of_nonneg_left (hB j) (Nat.cast_nonneg _)))

theorem w119883 (w727006 : w291650) {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w168457 (g i) ≤ B) : w168457 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w195207, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((w727006 F).2 (g a) (∑ i ∈ s, g i)).2.1
    have h4 : max (w168457 (g a)) (w168457 (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (by linarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)]) h2
    linarith

theorem w177862 (w727006 : w291650) {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i j, w168457 (A i j) ≤ B) :
    w168457 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have w220495 : ∀ π : Equiv.Perm μ, w168457 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hp : w168457 (∏ i, A (π i) i) ≤ Fintype.card μ * B :=
      (w755273 w727006 _ _).trans ((Finset.sum_le_sum fun i _ => h (π i) i).trans (by simp))
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, ((w727006 F).2 _ 0).2.2.1]
  refine (w119883 w727006 _ _ (by positivity) fun π _ => w220495 π).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_perm]

theorem w780636 (w727006 : w291650) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, w168457 (P.coeff m) ≤ A) (hQ : ∀ m, w168457 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    w168457 ((P - Q).coeff m) ≤ max A B + 1 := by
  rw [coeff_sub, sub_eq_add_neg]
  have h := ((w727006 F).2 (P.coeff m) (-Q.coeff m)).2.1
  rw [((w727006 F).2 (Q.coeff m) 0).2.2.1] at h
  linarith [max_le_max (hP m) (hQ m)]

theorem w450406 (w727006 : w291650) {ι : Type} {P Q : MvPolynomial ι (𝓞 F)} {A B : ℝ}
    (hP : ∀ m, w168457 (P.coeff m) ≤ A) (hQ : ∀ m, w168457 (Q.coeff m) ≤ B) (m : ι →₀ ℕ) :
    w168457 ((P + Q).coeff m) ≤ max A B + 1 := by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  linarith [((w727006 F).2 (P.coeff m) (Q.coeff m)).2.1, max_le_max (hP m) (hQ m)]

theorem w301475 {ι : Type} {P : MvPolynomial ι (𝓞 F)} {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ m, w168457 (P.coeff m) ≤ A) (s : ι) (m : ι →₀ ℕ) : w168457 ((X s * P).coeff m) ≤ A := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · exact hP _
  · rwa [w195207]

theorem w958610 {ι κ : Type} {f : ι → κ} (hf : Function.Injective f) {P : MvPolynomial ι (𝓞 F)} {A : ℝ}
    (hA : 0 ≤ A) (hP : ∀ m, w168457 (P.coeff m) ≤ A) (m : κ →₀ ℕ) : w168457 ((rename f P).coeff m) ≤ A := by
  by_cases h : ∃ u, Finsupp.mapDomain f u = m
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · rw [coeff_rename_eq_zero f P m fun u hu => (h ⟨u, hu⟩).elim, w195207]
    exact hA

theorem w722829 (w727006 : w291650) {ι : Type} (s m : ι →₀ ℕ) :
    w168457 ((monomial s (1 : 𝓞 F)).coeff m) ≤ 0 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · rw [w555382 w727006]
  · rw [w195207]

theorem w963236 (w727006 : w291650) {ι : Type} (s : ι) (m : ι →₀ ℕ) : w168457 ((X s : MvPolynomial ι (𝓞 F)).coeff m) ≤ 0 := by
  have h := X_pow_eq_monomial (R := 𝓞 F) (n := s) (e := 1)
  rw [pow_one] at h
  rw [h]
  exact w722829 w727006 _ m


theorem w619459 (w727006 : w291650) {α β σ μ : Type} (den : MvPolynomial α (𝓞 F))
    (num : β → MvPolynomial α (𝓞 F)) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hden : ∀ m, w168457 (den.coeff m) ≤ B) (hnum : ∀ l m, w168457 ((num l).coeff m) ≤ B) (q : β ⊕ Bool ⊕ μ × μ)
    (m : v409706 α β μ →₀ ℕ) : w168457 ((w101214 den num e u a E mon q).coeff m) ≤ B + 2 := by
  have hinj : Function.Injective (Sum.inl ∘ Sum.inl : α → v409706 α β μ) :=
    Sum.inl_injective.comp Sum.inl_injective
  rcases q with l | s | ⟨b, i⟩
  · have h := w780636 w727006 (P := rename (Sum.inl ∘ Sum.inl) den * X (Sum.inl (Sum.inr l)))
      (fun m => by rw [mul_comm]; exact w301475 hB (w958610 hinj hB hden) _ m)
      (w958610 hinj hB (hnum l)) m
    rw [max_self] at h
    simp only [w101214]
    linarith
  · cases s
    · have h := w780636 w727006 (w963236 (F := F) w727006 (Sum.inr (Sum.inl 1)))
        (w301475 hB (w958610 hinj hB hden) (Sum.inr (Sum.inl 0))) m
      rw [max_eq_right hB] at h
      simp only [w101214]
      linarith
    · have h := w780636 w727006 (w963236 (F := F) w727006 (Sum.inr (Sum.inl 2)))
        (w722829 (F := F) w727006
          ((Finsupp.single (Sum.inl (Sum.inl u)) a) + Finsupp.single (Sum.inr (Sum.inl 1)) E)) m
      rw [max_self] at h
      simp only [w101214, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      linarith
  · have h := w780636 w727006 (w963236 (F := F) w727006 (Sum.inr (Sum.inr (Sum.inr (b, i, true)))))
      (w450406 w727006 (w301475 le_rfl (w722829 (F := F) w727006
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl ∘ e) (mon i))) (Sum.inr (Sum.inr (Sum.inl b))))
        (w301475 le_rfl (w963236 (F := F) w727006 (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))
          (Sum.inr (Sum.inl 3)))) m
    simp only [w101214, rename_monomial]
    refine h.trans ?_
    have : max (0 : ℝ) (max 0 0 + 1) + 1 = 2 := by norm_num
    linarith

theorem w717106 {α β σ μ R : Type} [CommRing R] [Nontrivial R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) {N D : ℕ}
    (hden : den.totalDegree ≤ N) (hnum : ∀ l, (num l).totalDegree ≤ N) (w295639 : ∀ i, Finsupp.degree (mon i) ≤ D)
    (q : β ⊕ Bool ⊕ μ × μ) : (w101214 den num e u a E mon q).totalDegree ≤ N + a + E + D + 2 := by
  rcases q with l | s | ⟨b, i⟩
  · simp only [w101214]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → v409706 α β μ) den).trans hden
      omega
    · have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → v409706 α β μ) (num l)).trans (hnum l)
      omega
  · cases s
    · simp only [w101214]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl ∘ Sum.inl : α → v409706 α β μ) den).trans hden
      omega
    · simp only [w101214]
      refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_X_pow, totalDegree_X_pow]
      omega
  · simp only [w101214]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ((totalDegree_add _ _).trans
      (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))
    · rw [totalDegree_X]
      have h1 := (totalDegree_rename_le (Sum.inl ∘ Sum.inl ∘ e : σ → v409706 α β μ) (monomial (mon i) (1 : R))).trans
        (totalDegree_monomial_le (mon i) 1)
      have h2 : ((mon i).sum fun _ => id) = Finsupp.degree (mon i) := by
        rw [Finsupp.degree_apply]
        rfl
      have := w295639 i
      omega
    · rw [totalDegree_X, totalDegree_X]
      omega

end w975306

open w975306 in
theorem w558715 : w491469 := by
  intro w727006 short bound w331937 w127820 γ α β σ _ _ _ den num e u k d a E μ _ _ mon r hr
  obtain ⟨w779472, hCs⟩ := short d μ
  obtain ⟨w450218, hCB⟩ := w331937 d
  obtain ⟨w982008, w070265⟩ := bound γ α den
  choose w856897 w815254 using fun l => bound γ α (num l)
  set N : ℕ := w982008 + ∑ l, w856897 l
  have w421596 : w982008 ≤ N := Nat.le_add_right _ _
  have w119187 : ∀ l, w856897 l ≤ N := fun l =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
  set w806956 : ℕ := ∑ i, Finsupp.degree (mon i)
  have w842495 : ∀ i, Finsupp.degree (mon i) ≤ w806956 := fun i =>
    Finset.single_le_sum (f := fun i => Finsupp.degree (mon i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set K : ℝ := k + 1 with hK
  set W : ℝ := r + w806956 * k + |w779472| + 1 with hW
  set cG : ℝ := N * K + |w450218| with w344235
  set cm : ℝ := W + |w779472| with w672386
  set w977288 : ℝ := Fintype.card μ * cm + (Fintype.card μ).factorial with w633315
  set C : ℝ := k + N * K + (d * (N * K) + |w450218|) + cG + (a * k + E * cG) + 2 * W + cm + w977288 + (d + 1) * |w450218| +
    (N + 2) + ((N + a + E + w806956 + 2 : ℕ) : ℝ) + |w779472| with hC
  have w759814 := abs_nonneg w450218
  have w656579 := abs_nonneg w779472
  have n1 : 0 ≤ (k : ℝ) := by positivity
  have w570428 : 0 ≤ (N : ℝ) * K := by positivity
  have w074350 : 0 ≤ (d : ℝ) * (N * K) := by positivity
  have w809400 : 0 ≤ cG := by rw [w344235]; positivity
  have w888237 : 0 ≤ (a : ℝ) * k + E * cG := by positivity
  have w539055 : 0 ≤ W := by
    have : 0 ≤ (w806956 : ℝ) * k := by positivity
    linarith
  have w892391 : 0 ≤ cm := by linarith
  have w533896 : 0 ≤ w977288 := by rw [w633315]; positivity
  have w211120 : 0 ≤ ((d : ℝ) + 1) * |w450218| := by positivity
  have w002111 : 0 ≤ ((N + a + E + w806956 + 2 : ℕ) : ℝ) := by positivity
  have w819175 : 0 ≤ C := by linarith
  refine ⟨C, w819175, ?_⟩
  intro F _ _ hd ρ J c z τ M hρ w653026 hP hrel
  have w148091 : 1 ≤ w627752 F := (w727006 F).1
  have w298106 : 1 ≤ ρ * J := w148091.trans hP.discr
  have w632629 : 0 < J := pos_of_mul_pos_right (by linarith) hρ.le
  have w347347 : ρ * J ≤ J := mul_le_of_le_one_left w632629.le w653026
  have hJ1 : 1 ≤ J := by linarith
  have w036293 : w627752 F ≤ J := hP.discr.trans w347347
  have w413845 : ∀ c' : ℝ, c' ≤ C → c' * J ≤ C * J := fun c' h => mul_le_mul_of_nonneg_right h w632629.le
  have w492424 : 0 ≤ (k : ℝ) * J := by positivity
  have w439717 : K * J = k * J + J := by rw [hK]; ring
  have hz : ∀ l, w168457 (z l) ≤ k * J := fun l =>
    (hP.size l).1.trans (mul_le_mul_of_nonneg_right (hP.size l).2 w632629.le)
  have w982931 : ∀ g, w168457 (c g) ≤ K * J := fun g => by linarith [hP.small g]
  have w769612 : ∀ l, w168457 (z l) ≤ K * J := fun l => by linarith [hz l]
  have w348015 : w450218 * w627752 F ≤ |w450218| * J :=
    (mul_le_mul_of_nonneg_right (le_abs_self w450218) (by linarith)).trans (mul_le_mul_of_nonneg_left w036293 w759814)
  have w577311 : w779472 * w627752 F ≤ |w779472| * w627752 F := mul_le_mul_of_nonneg_right (le_abs_self w779472) (by linarith)
  have w171105 : |w779472| * w627752 F ≤ |w779472| * J := mul_le_mul_of_nonneg_left w036293 w656579
  set D := w021680 c (z ∘ Sum.inl) den with w134855
  have w348618 : w168457 D ≤ N * K * J := by
    have h := (w070265.2 F c (K * J) (by linarith) w982931).2 (z ∘ Sum.inl) fun l => w769612 _
    have : (w982008 : ℝ) * (K * J) ≤ N * (K * J) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast w421596) (by linarith)
    linarith
  obtain ⟨ζ, w396909, hζ, hG, hnorm⟩ := hCB F hd D (w168457 D) hP.w330723 le_rfl
  have w912953 : w168457 (ζ * D) ≤ cG * J := by rw [w344235]; linarith
  have w045549 : w168457 ζ ≤ (d * (N * K) + |w450218|) * J := by
    have := mul_le_mul_of_nonneg_left w348618 (Nat.cast_nonneg d)
    linarith
  set y : μ → 𝓞 F := fun i => (mon i).prod fun j m => z (.inl (e j)) ^ m
  have hy : ∀ i, w168457 (y i) ≤ w806956 * k * J := fun i =>
    (w238956 w727006 (mon i) (fun j => z (.inl (e j))) fun j => hz _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w842495 i) (by positivity))
  set w842811 : ℝ := r * J + w806956 * k * J + |w779472| * w627752 F with w244328
  have w422802 : 0 < r * J := mul_pos hr w632629
  have w621161 : 0 ≤ w842811 := by
    have : 0 ≤ (w806956 : ℝ) * k * J := by positivity
    have : 0 ≤ |w779472| * w627752 F := mul_nonneg w656579 (by linarith)
    linarith
  set w : ℕ := ⌈Real.exp w842811⌉₊
  have w603626 : 1 ≤ Real.exp w842811 := Real.one_le_exp w621161
  have w416062 : Real.exp w842811 ≤ w := Nat.le_ceil _
  have hw1 : 1 ≤ w := by exact_mod_cast w603626.trans w416062
  have hw0 : 0 < w := hw1
  have w398848 : (0 : ℝ) < w := by exact_mod_cast hw0
  have w076994 : w842811 ≤ Real.log w := (Real.log_exp w842811).symm.le.trans (Real.log_le_log (Real.exp_pos _) w416062)
  have w751901 : Real.log w ≤ w842811 + 1 := by
    have w827890 : (w : ℝ) < Real.exp w842811 + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h2 : (w : ℝ) ≤ Real.exp (w842811 + 1) := by
      rw [Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos w842811).le
      linarith
    exact (Real.log_le_log w398848 h2).trans (Real.log_exp _).le
  have w124252 : Real.log w ≤ W * J := by
    rw [hW]
    linarith
  have w245665 : w168457 (w : 𝓞 F) = Real.log w := by
    rw [w535460 w727006]
    unfold v023688
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast hw1)]
  obtain ⟨t, v, w557112, w700477⟩ := hCs F hd y w (r * J) (w806956 * k * J) w422802.le hy (by linarith) hrel
  have w542088 : ∀ b i, w168457 (t b * y i + (w : 𝓞 F) * v b i) ≤ cm * J := fun b i => by
    rw [w672386]
    linarith [(w700477 b i).1]
  have w669565 : ∀ b, w168457 (t b) ≤ 2 * W * J := fun b => by linarith [(w700477 b b).2.1]
  have w213830 : ∀ b i, w168457 (v b i) ≤ 2 * W * J := fun b i => by linarith [(w700477 b i).2.2]
  set x : v409706 α β μ → 𝓞 F := Sum.elim z (Sum.elim ![ζ, ζ * D, z (.inl u) ^ a * (ζ * D) ^ E, (w : 𝓞 F)]
    (Sum.elim t fun p => if p.2.2 then t p.1 * y p.2.1 + (w : 𝓞 F) * v p.1 p.2.1 else v p.1 p.2.1))
  have w000881 : ∀ g, eval (z ∘ Sum.inl) (specialize c g) = w021680 c (z ∘ Sum.inl) g := fun g =>
    w127820 γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) g
  have hden : ∀ m, w168457 ((specialize c den).coeff m) ≤ N * (ρ * J) := fun m =>
    ((w070265.2 F c (ρ * J) w298106 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w421596) (by linarith))
  have hnum : ∀ l m, w168457 ((specialize c (num l)).coeff m) ≤ N * (ρ * J) := fun l m =>
    (((w815254 l).2 F c (ρ * J) w298106 hP.small).1 m).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w119187 l) (by linarith))
  refine ⟨x, w, fun l => rfl, ?_, rfl, rfl, rfl, hw0, w396909, w557112, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rintro (l | s | ⟨b, i⟩)
    · show eval x (rename (Sum.inl ∘ Sum.inl) (specialize c den) * X (Sum.inl (Sum.inr l)) -
        rename (Sum.inl ∘ Sum.inl) (specialize c (num l))) = 0
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      show eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) - eval (z ∘ Sum.inl) (specialize c (num l)) = 0
      rw [w000881, w000881, hP.rel l, sub_self]
    · cases s
      · show eval x (X (Sum.inr (Sum.inl 1)) - X (Sum.inr (Sum.inl 0)) * rename (Sum.inl ∘ Sum.inl)
          (specialize c den)) = 0
        rw [map_sub, map_mul, eval_X, eval_X, eval_rename]
        show ζ * D - ζ * eval (z ∘ Sum.inl) (specialize c den) = 0
        rw [w000881, ← w134855, sub_self]
      · show eval x (X (Sum.inr (Sum.inl 2)) - X (Sum.inl (Sum.inl u)) ^ a * X (Sum.inr (Sum.inl 1)) ^ E) = 0
        rw [map_sub, map_mul, map_pow, map_pow, eval_X, eval_X, eval_X]
        exact sub_self _
    · show eval x (X (Sum.inr (Sum.inr (Sum.inr (b, i, true)))) - (X (Sum.inr (Sum.inr (Sum.inl b))) *
        rename (Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) + X (Sum.inr (Sum.inl 3)) *
          X (Sum.inr (Sum.inr (Sum.inr (b, i, false)))))) = 0
      rw [map_sub, map_add, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X, eval_rename, eval_monomial, one_mul]
      exact sub_self (t b * y i + (w : 𝓞 F) * v b i)
  ·
    rintro (l | i | b | ⟨b, i, s⟩)
    · exact (hz l).trans (w413845 _ (by linarith))
    · fin_cases i
      · exact w045549.trans (w413845 _ (by linarith))
      · exact w912953.trans (w413845 _ (by linarith))
      · show w168457 (z (.inl u) ^ a * (ζ * D) ^ E) ≤ C * J
        have h1 := ((w727006 F).2 (z (.inl u) ^ a) ((ζ * D) ^ E)).1
        have h2 := (w200685 w727006 (z (.inl u)) a).trans (mul_le_mul_of_nonneg_left (hz (.inl u)) (Nat.cast_nonneg a))
        have h3 := (w200685 w727006 (ζ * D) E).trans (mul_le_mul_of_nonneg_left w912953 (Nat.cast_nonneg E))
        have h4 := w413845 (a * k + E * cG) (by linarith)
        linarith
      · show w168457 (w : 𝓞 F) ≤ C * J
        have := w413845 (2 * W) (by linarith)
        linarith
    · show w168457 (t b) ≤ C * J
      have := w413845 (2 * W) (by linarith)
      linarith [w669565 b]
    · cases s
      · show w168457 (v b i) ≤ C * J
        have := w413845 (2 * W) (by linarith)
        linarith [w213830 b i]
      · exact (w542088 b i).trans (w413845 _ (by linarith))
  ·
    have := w413845 W (by linarith)
    linarith
  ·
    intro b j
    show w168457 (t b * y j + (w : 𝓞 F) * v b j) ≤ Real.log w - r * J / 2 + C * w627752 F
    have := mul_le_mul_of_nonneg_right (show |w779472| ≤ C by linarith) (show 0 ≤ w627752 F by linarith)
    linarith [(w700477 b j).1]
  ·
    show (d : ℝ) * w168457 (ζ * D) ≤ v023688 (Algebra.norm ℤ (ζ * D)) + C * w627752 F
    have h1 := mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg d)
    have h2 : ((d : ℝ) + 1) * w450218 * w627752 F ≤ ((d : ℝ) + 1) * |w450218| * w627752 F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self w450218) (by positivity)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (show ((d : ℝ) + 1) * |w450218| ≤ C by linarith) (show 0 ≤ w627752 F by linarith)
    linarith
  ·
    show w168457 (ζ * D * D * (w : 𝓞 F) * (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det) ≤ C * J
    have h1 := ((w727006 F).2 (ζ * D * D * (w : 𝓞 F)) (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j).det).1
    have h2 := ((w727006 F).2 (ζ * D * D) (w : 𝓞 F)).1
    have h3 := ((w727006 F).2 (ζ * D) D).1
    have h4 := w177862 w727006 (Matrix.of fun b j => t b * y j + (w : 𝓞 F) * v b j)
      (mul_nonneg w892391 w632629.le) fun b j => w542088 b j
    have h5 : (Fintype.card μ : ℝ) * (cm * J) + (Fintype.card μ).factorial ≤ w977288 * J := by
      have : ((Fintype.card μ).factorial : ℝ) * 1 ≤ (Fintype.card μ).factorial * J :=
        mul_le_mul_of_nonneg_left hJ1 (Nat.cast_nonneg _)
      rw [w633315]
      linarith
    have w911673 := w413845 (cG + N * K + W + w977288) (by linarith)
    linarith
  ·
    intro q
    refine ⟨?_, fun m => ?_⟩
    · have h := w717106 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        ((w070265.1 _ c).trans w421596) (fun l => ((w815254 l).1 _ c).trans (w119187 l)) w842495 q
      have h' : ((w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤
          ((N + a + E + w806956 + 2 : ℕ) : ℝ) := by exact_mod_cast h
      linarith
    · have h := w619459 w727006 (specialize c den) (fun l => specialize c (num l)) e u a E mon
        (by positivity) hden hnum q m
      have h2 := mul_le_mul_of_nonneg_right (show (N : ℝ) + 2 ≤ C by linarith) (show 0 ≤ ρ * J by linarith)
      linarith

end w439130.v262029.w487073.w836271
