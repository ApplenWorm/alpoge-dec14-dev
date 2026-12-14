import P.M83655
import P.M33132

noncomputable section
namespace w439130.w078010
open NumberField Module
open w439130.One (lead w255620)

section w956067
variable {R ι : Type} [CommRing R] {n : ℕ}

private lemma w181217 (N : Matrix ι (Fin n) R) (D : Fin n → R) (τ : Fin n → ι)
    (i : Fin (n + 1)) :
    lead (N * Matrix.diagonal D) τ i = lead N τ i * ∏ k : Fin i, D (Fin.castLE i.is_le k) := by
  unfold lead
  rw [show (N * Matrix.diagonal D).submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) =
      N.submatrix (τ ∘ Fin.castLE i.is_le) (Fin.castLE i.is_le) *
        Matrix.diagonal fun k => D (Fin.castLE i.is_le k) by
    ext a b; simp [Matrix.mul_diagonal]]
  rw [Matrix.det_mul, Matrix.det_diagonal]

private lemma w902732 {s : ℕ} (N : Matrix ι (Fin n) R) (ν : Matrix ι (Fin s) R)
    (hsn : s ≤ n) (j : Fin (s + 1))
    (hN : ∀ l (k : Fin n) (hk : (k : ℕ) < j), N l k = ν l ⟨k, by omega⟩) (τ : Fin n → ι) :
    lead N τ ⟨j, by omega⟩ = lead ν (τ ∘ Fin.castLE hsn) j :=
  congrArg Matrix.det (Matrix.ext fun _ q => hN _ _ q.isLt)

private lemma v201175 {s : ℕ} (hsn : s ≤ n) (τ' : Fin s → ι) (τ₀ : Fin n → ι) :
    (fun i : Fin n => if h : (i : ℕ) < s then τ' ⟨i, h⟩ else τ₀ i) ∘ Fin.castLE hsn = τ' := by
  funext k; simp [k.isLt]

private lemma w845182 (f : Fin n → ℝ) (j : ℕ) (h : j ≤ n) :
    ∑ i, f i = ∑ k : Fin j, f (Fin.castLE h k) + ∑ i : Fin n with j ≤ i.val, f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => j ≤ i.val),
    add_comm]
  congr 1
  refine (Finset.sum_bij (fun k _ => Fin.castLE h k) (by simp) (fun a _ b _ hab =>
    Fin.castLE_injective h hab) ?_ (by simp)).symm
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma w603243 {L : Type} [Field L] (w : AbsoluteValue L ℝ) (u : ℤˣ) (x : L) :
    w (((u : ℤ) : L) * x) = w x := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma w120178 {L : Type} [Field L] [Fintype ι] [DecidableEq ι]
    (w : AbsoluteValue L ℝ) (M : Matrix ι (Fin n) L) (τ e : Fin n ≃ ι) :
    w (lead M τ (Fin.last n)) = w (M.submatrix e id).det := by
  have h : M.submatrix τ id = (M.submatrix e id).submatrix (τ.trans e.symm) id := by
    ext a b; simp
  change w (M.submatrix τ id).det = _
  rw [h, Matrix.det_permute, w603243]

private lemma w348761 {L : Type} [Field L] (w : AbsoluteValue L ℝ) {M : Matrix ι (Fin n) L}
    {τ : Fin n ≃ ι} {Y : Matrix ι (Fin n) L} {B : Matrix (Fin n) (Fin n) L}
    (hF : v409455 M τ Y B) (hl : ∀ i, lead M τ i ≠ 0) (j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin n with j ≤ i.val, Real.log (w (B i i)) =
      Real.log (w (lead M τ (Fin.last n))) - Real.log (w (lead M τ ⟨j, by omega⟩)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => Real.log (w (lead M τ ⟨min m n, by omega⟩)) :=
    ⟨_, rfl⟩
  have key : ∀ i : Fin n, Real.log (w (B i i)) = f (i + 1) - f i := by
    intro i
    have h1 : B i i = lead M τ i.succ / lead M τ i.castSucc := by
      rw [eq_div_iff (hl _)]; exact hF.2.2.1 i
    have e1 : (⟨min (i + 1) n, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext (by simp)
    have e2 : (⟨min i n, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    simp only [hf, e1, e2, h1, map_div₀]
    exact Real.log_div (w.pos (hl _)).ne' (w.pos (hl _)).ne'
  have w694113 : f n = Real.log (w (lead M τ (Fin.last n))) := by
    have h3 : (⟨min n n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (min_self n)
    rw [hf]; dsimp only; rw [h3]
  have w033666 : f j = Real.log (w (lead M τ ⟨j, by omega⟩)) := by
    have h4 : (⟨min j n, by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ := Fin.ext (min_eq_left hj)
    rw [hf]; dsimp only; rw [h4]
  rw [← w694113, ← w033666, Finset.sum_filter]
  calc ∑ i : Fin n, (if j ≤ (i : ℕ) then Real.log (w (B i i)) else 0)
      = ∑ i : Fin n, (f (max ((i : ℕ) + 1) j) - f (max (i : ℕ) j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [key, max_eq_left (by omega), max_eq_left h]
        · rw [max_eq_right (by omega), max_eq_right (by omega), sub_self]
    _ = f (max n j) - f (max 0 j) := by
        rw [Fin.sum_univ_eq_sum_range (fun m => f (max (m + 1) j) - f (max m j)) n]
        exact Finset.sum_range_sub (fun m => f (max m j)) n
    _ = f n - f j := by rw [max_eq_left hj, max_eq_right (Nat.zero_le _)]
end w956067

section Point
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type} (d : w329416 F s r)

omit [NumberField F] in
private lemma w457919 (κ : v088177 (Fin s ⊕ Fin r)) (u : F) :
    (w633279 κ u).det = if κ.kind = 1 then ((κ.e κ.i₀ : F) / u)⁻¹ else 1 := by
  unfold w633279
  split_ifs
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    have h := Matrix.det_updateCol_sum (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) κ.i₀
      fun l => (κ.e l : F) / u
    simp only [Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Matrix.det_one] at h
    rw [h]
  · exact Matrix.det_one

private lemma w442470 {κ : v088177 (Fin s ⊕ Fin r)} {W : ℕ} (hκ : κ.w225876 W) {u : F}
    (hu : u ≠ 0) : (w633279 κ u).det ≠ 0 := by
  rw [w457919]
  split_ifs with h1
  · exact inv_ne_zero (div_ne_zero (Int.cast_ne_zero.mpr (hκ.2.2 h1)) hu)
  · exact one_ne_zero

private lemma w627796 : 0 < d.v563462 := Nat.ceil_pos.mpr (Real.exp_pos _)

private lemma w277821 (b : Bool) : d.w885375 b ≠ 0 := by
  unfold w329416.w885375; split_ifs
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr (w627796 d).ne')
  · exact one_ne_zero

private lemma w792933 (ch : w486665 s r φ) (κ : v088177 (Fin s ⊕ Fin r)) (j : ℕ) :
    ((d.w326119 ch κ j).submatrix finSumFinEquiv.symm id).det =
      (w633279 κ (d.u κ.real)).det *
        ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det *
        ∏ k, d.w885375 κ.real ^ d.size j k := by
  unfold w329416.w326119
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,
    Matrix.submatrix_mul _ _ _ finSumFinEquiv.symm _ finSumFinEquiv.symm.bijective,
    Matrix.submatrix_id_id, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    Matrix.det_diagonal]

private lemma w965604 (ch : w486665 s r φ) (Φ : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F)
    (j : ℕ) (hjs : j ≤ s) (l : Fin s ⊕ Fin r) (k : Fin (s + r)) (hk : (k : ℕ) < j) :
    (Φ * d.v761929 (ch.π j) j) l k = (Φ * d.ν) l ⟨k, by omega⟩ := by
  have w099518 : (k : ℕ) < s := by omega
  simp [Matrix.mul_apply, w329416.v761929, hk, w099518]

private lemma w621720 (ch : w486665 s r φ) (w : AbsoluteValue F ℝ)
    (κ : v088177 (Fin s ⊕ Fin r)) (j : ℕ) (τ : Fin (s + r) ≃ Fin s ⊕ Fin r)
    (h1 : (w633279 κ (d.u κ.real)).det ≠ 0)
    (h2 : ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    Real.log (w (lead (d.w326119 ch κ j) τ (Fin.last _))) =
      Real.log (w (w633279 κ (d.u κ.real)).det) +
        Real.log (w ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det) +
        ∑ k, (d.size j k : ℝ) * Real.log (w (d.w885375 κ.real)) := by
  have hA := (w.pos h1).ne'
  have hB := (w.pos h2).ne'
  have hC : ∀ k, w (d.w885375 κ.real ^ d.size j k) ≠ 0 :=
    fun k => (w.pos (pow_ne_zero _ (w277821 d _))).ne'
  rw [w120178 w _ τ finSumFinEquiv.symm, w792933, map_mul, map_mul, map_prod,
    Real.log_mul (mul_ne_zero hA hB) (Finset.prod_ne_zero_iff.mpr fun k _ => hC k),
    Real.log_mul hA hB, Real.log_prod fun k _ => hC k]
  simp only [map_pow, Real.log_pow]

private lemma w484895 (w837922 : w255620) (w635243 : v628191) {g : ℕ}
    {ch : w486665 s r φ} (hC : w364175 d g ch) (w : AbsoluteValue F ℝ)
    {κ : v088177 (Fin s ⊕ Fin r)} (hκ : κ.w225876 d.W) (hu : d.u κ.real ≠ 0) (j : Fin (s + 1)) :
    (∀ i, lead (d.w326119 ch κ j) (w399883 w (d.w326119 ch κ j)) i ≠ 0) ∧
    (∀ i l, w (w439130.One.v015178 (d.w326119 ch κ j) (w399883 w (d.w326119 ch κ j)) i l) ≤
      w (lead (d.w326119 ch κ j) (w399883 w (d.w326119 ch κ j)) i.succ)) ∧
    v409455 (d.w326119 ch κ j) (w399883 w (d.w326119 ch κ j))
      (d.w748518 ch (ch.cls κ fun j => w399883 w (d.w326119 ch κ j)) j).1
      (d.w748518 ch (ch.cls κ fun j => w399883 w (d.w326119 ch κ j)) j).2 := by
  set M := d.w326119 ch κ j with hM
  have w557112 : lead M finSumFinEquiv.symm (Fin.last _) ≠ 0 := by
    change (M.submatrix finSumFinEquiv.symm id).det ≠ 0
    rw [hM, w792933]
    exact mul_ne_zero (mul_ne_zero (w442470 hκ hu) (hC.2.2.1 j))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (w277821 d _))
  obtain ⟨τ, hτ, w770460⟩ := w837922 F _ w _ M _ w557112
  have hspec : (∀ i, lead M (w399883 w M) i ≠ 0) ∧
      ∀ i l, w (w439130.One.v015178 M (w399883 w M) i l) ≤ w (lead M (w399883 w M) i.succ) :=
    Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
      (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (w439130.One.v015178 M τ i l) ≤ w (lead M τ i.succ))
      ⟨τ, hτ, fun i l => (w770460 i).1 l⟩
  refine ⟨hspec.1, hspec.2, ?_⟩
  have w472461 : ch.order (ch.cls κ fun j => w399883 w (d.w326119 ch κ j))
      (Fin.ofNat _ (j : ℕ)) = w399883 w M := by
    rw [(hC.2.1 κ hκ _).2]
    simp [hM]
  unfold w329416.w748518
  rw [(hC.2.1 κ hκ _).1, w472461, ← hM]
  unfold v259879
  rw [ite_eq_left_of_eq_true _ _ (eq_true hspec.1)]
  obtain ⟨Y, B, w881476⟩ := w635243 F _ _ M _ hspec.1
  exact Classical.epsilon_spec (p := fun p : _ × _ => v409455 M (w399883 w M) p.1 p.2)
    ⟨(Y, B), w881476⟩

private lemma w320726 {x : F} (hx : x ≠ 0) (T : Finset (FinitePlace F))
    (hT : ∀ w ∉ T, w x = 1) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w x) + ∑ w ∈ T, Real.log (w x) = 0 := by
  have h := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun w hw => by
    by_contra h'; exact hw (hT w h')] at h
  have hI : ∀ w : InfinitePlace F, w x ^ w.mult ≠ 0 := fun w => pow_ne_zero _ (w.1.pos hx).ne'
  have hF : ∀ w : FinitePlace F, w x ≠ 0 := fun w => (w.1.pos hx).ne'
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => hI w)
    (Finset.prod_ne_zero_iff.mpr fun w _ => hF w), Real.log_prod fun w _ => hI w,
    Real.log_prod fun w _ => hF w, Real.log_one] at this
  simpa [Real.log_pow] using this
end Point

theorem w738485 : w055978 := by
  classical
  intro w837922 w635243 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -, -⟩ := hP
  obtain ⟨hu, w546330, hκ₁, -⟩ := hK
  have hjn : (j : ℕ) ≤ s + r := by omega
  have hjs : (j : ℕ) ≤ s := by omega
  have hδ := hC.2.2.1 j
  have hI := fun w : InfinitePlace F => w484895 d w837922 w635243 hC w.1 (w546330 w).1 (hu _).1 j
  have hF := fun w : FinitePlace F => w484895 d w837922 w635243 hC w.1 (hκ₁ w).1 (hu _).1 j
  obtain ⟨T, hST, hT⟩ : ∃ T : Finset (FinitePlace F), S ⊆ T ∧ ∀ w ∉ T,
      ∀ τ i, lead (d.v761929 (ch.π j) j) τ i ≠ 0 → w (lead (d.v761929 (ch.π j) j) τ i) = 1 := by
    have hX : (⋃ p : (Fin (s + r) → Fin s ⊕ Fin r) × Fin (s + r + 1),
        {w : FinitePlace F | lead (d.v761929 (ch.π j) j) p.1 p.2 ≠ 0 ∧
          w (lead (d.v761929 (ch.π j) j) p.1 p.2) ≠ 1}).Finite := by
      refine Set.finite_iUnion fun p => ?_
      by_cases h : lead (d.v761929 (ch.π j) j) p.1 p.2 = 0
      · simp [h]
      · exact (FinitePlace.hasFiniteMulSupport h).subset fun w hw => hw.2
    refine ⟨S ∪ hX.toFinset, Finset.subset_union_left, fun w hw τ i w713276 => ?_⟩
    by_contra h
    exact hw (Finset.mem_union_right _
      (hX.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨(τ, i), w713276, h⟩)))
  have w269173 : ∀ w : FinitePlace F, d.w326119 ch (d.κ₁ w) j =
      w633279 (d.κ₁ w) (d.u false) * d.v761929 (ch.π j) j := by
    intro w; simp [w329416.w326119, w329416.w885375, (hκ₁ w).2.1]
  have w247499 : ∀ w : FinitePlace F, w ∉ S → d.w326119 ch (d.κ₁ w) j = d.v761929 (ch.π j) j := by
    intro w hw
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    rw [w269173, w633279]; simp [h0]
  have hMI : ∀ w : InfinitePlace F, d.w326119 ch (d.w568087 w) j =
      (1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.v761929 (ch.π j) j * Matrix.diagonal fun k =>
          ((d.v563462 : F)⁻¹) ^ d.size j k := by
    intro w
    have h2 : (d.w568087 w).kind ≠ 1 := by rw [(w546330 w).2.2.1]; decide
    simp [w329416.w326119, w633279, h2, w329416.w885375, (w546330 w).2.1]
  obtain ⟨w523171, w446975⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.w326119 ch (d.w568087 w) j) (w399883 w.1 (d.w326119 ch (d.w568087 w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨w096610, hnI⟩ : ∃ f : InfinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.w326119 ch (d.w568087 w) j) (w399883 w.1 (d.w326119 ch (d.w568087 w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  obtain ⟨lF, w826719⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.w326119 ch (d.κ₁ w) j) (w399883 w.1 (d.w326119 ch (d.κ₁ w) j))
      ⟨j, by omega⟩)) := ⟨_, rfl⟩
  obtain ⟨w824006, w484146⟩ : ∃ f : FinitePlace F → ℝ, f = fun w => Real.log (w (lead
      (d.w326119 ch (d.κ₁ w) j) (w399883 w.1 (d.w326119 ch (d.κ₁ w) j))
      (Fin.last _))) := ⟨_, rfl⟩
  have w169087 : d.w464261 ch j =
      -(∑ w : InfinitePlace F, (w.mult : ℝ) * (w096610 w - w523171 w) + ∑ w ∈ T, (w824006 w - lF w)) := by
    have w249795 : ∀ w : InfinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w546580 ch w) j).2 i i)) = w096610 w - w523171 w := by
      intro w; rw [hnI, w446975]; exact w348761 w.1 (hI w).2.2 (hI w).1 j hjn
    have w295084 : ∀ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) = w824006 w - lF w := by
      intro w; rw [w484146, w826719]; exact w348761 w.1 (hF w).2.2 (hF w).1 j hjn
    have hsupp : ∀ w ∉ T, w824006 w - lF w = 0 := by
      intro w hw
      have hl := (hF w).1
      rw [w247499 w fun h => hw (hST h)] at hl
      rw [w484146, w826719]; dsimp only
      rw [w247499 w fun h => hw (hST h), hT w hw _ _ (hl _), hT w hw _ _ (hl _), Real.log_one,
        sub_self]
    unfold w329416.w464261
    simp_rw [w249795, w295084]
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun w hw => ?_]
    by_contra h; exact hw (hsupp w h)
  obtain ⟨δ, w930953⟩ : ∃ x : F, x = ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det :=
    ⟨_, rfl⟩
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w890199 : ∀ w : InfinitePlace F,
      w096610 w = Real.log (w δ) - ∑ k, (d.size j k : ℝ) * d.w220600 := by
    intro w
    have h2 : (d.w568087 w).kind ≠ 1 := by rw [(w546330 w).2.2.1]; decide
    have hs : w.1 (d.w885375 true) = (d.v563462 : ℝ)⁻¹ := by
      simp only [w329416.w885375, ↓reduceIte, map_inv₀]; exact congrArg _ (w.map_natCast _)
    rw [hnI, w930953]; dsimp only
    refine (w621720 d ch w.1 _ _ _ (w442470 (w546330 w).1 (hu _).1) hδ).trans ?_
    rw [w457919, (w546330 w).2.1, hs]
    simp [h2, Real.log_inv, w329416.w220600]
    rfl
  have w035044 : ∀ w : FinitePlace F, w824006 w =
      (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) + Real.log (w δ) := by
    intro w
    rw [w484146, w930953]; dsimp only
    refine (w621720 d ch w.1 _ _ _ (w442470 (hκ₁ w).1 (hu _).1) hδ).trans ?_
    rw [w457919, (hκ₁ w).2.1]
    simp only [w329416.w885375, Bool.false_eq_true, ite_false, map_one, Real.log_one,
      mul_zero, Finset.sum_const_zero, add_zero]
    congr 1
    split_ifs with h1
    · have he : w.1 ((d.κ₁ w).e (d.κ₁ w).i₀ : F) = 1 := ((hκ₁ w).2.2.2.2.2 h1).2
      show Real.log (w.1 _) = Real.log (w.1 _)
      rw [map_inv₀, map_div₀, he, one_div, inv_inv]
    · simp
  have w728137 := w320726 (w930953 ▸ hδ) T fun w hw => by
    rw [w930953]; exact hT w hw finSumFinEquiv.symm (Fin.last _) hδ
  have w062432 : ∑ w ∈ T, (if (d.κ₁ w).kind = 1 then Real.log (w (d.u false)) else 0) =
      -v115335 d S := by
    unfold v115335
    rw [neg_neg, Finset.sum_filter]
    refine (Finset.sum_subset hST fun w _ hw => ?_).symm
    have h0 : (d.κ₁ w).kind ≠ 1 := by rw [(hκ₁ w).2.2.1 hw]; decide
    simp [h0]
  have hN : ∑ w : InfinitePlace F, (w.mult : ℝ) * w096610 w + ∑ w ∈ T, w824006 w =
      -(finrank ℚ F * ∑ k, (d.size j k : ℝ) * d.w220600) - v115335 d S := by
    simp only [w890199, w035044, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, w062432]
    rw [← Finset.sum_mul, hm]
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) := ⟨_, rfl⟩
  have hfin : ∀ w ∈ T, ∀ τ : Fin s → Fin s ⊕ Fin r,
      w (lead (w633279 (d.κ₁ w) (d.u false) * d.ν) τ j) ≤ Real.exp (lF w) := by
    intro w _ τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j), d.w326119 ch (d.κ₁ w) j l k =
        (w633279 (d.κ₁ w) (d.u false) * d.ν) l ⟨k, by omega⟩ := by
      intro l k hk; rw [w269173]; exact w965604 d ch _ j hjs l k hk
    have hle := ((hF w).2.2.2.2.2.2.2 w.1 (hF w).2.1 1
      (Or.inr ⟨le_rfl, fun a b => map_add_le_max w a b⟩)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        w399883 w.1 (d.w326119 ch (d.κ₁ w) j) i) ⟨j, by omega⟩
    rw [w902732 _ _ (Nat.le_add_right s r) j hcol, v201175, one_mul] at hle
    rw [w826719]; dsimp only
    exact hle.trans_eq (Real.exp_log (w.1.pos ((hF w).1 _))).symm
  have hinf : ∀ (w : InfinitePlace F) (τ : Fin s → Fin s ⊕ Fin r), w (lead d.ν τ j) ≤
      Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + w523171 w + Q * d.w220600) := by
    intro w τ
    have hcol : ∀ l (k : Fin (s + r)) (hk : (k : ℕ) < j),
        ((1 : Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) * d.v761929 (ch.π j) j) l k =
          d.ν l ⟨k, by omega⟩ := by
      intro l k hk; rw [w965604 d ch 1 j hjs l k hk, Matrix.one_mul]
    have hle := ((hI w).2.2.2.2.2.2.2 w.1 (hI w).2.1 ((2 : ℝ) ^ (s + r) ^ 2)
      (Or.inl le_rfl)).2.2
      (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
        w399883 w.1 (d.w326119 ch (d.w568087 w) j) i) ⟨j, by omega⟩
    have hlead : lead (d.w326119 ch (d.w568087 w) j)
        (fun i : Fin (s + r) => if h : (i : ℕ) < s then τ ⟨i, h⟩ else
          w399883 w.1 (d.w326119 ch (d.w568087 w) j) i) ⟨j, by omega⟩ =
        lead d.ν τ j * ∏ k : Fin j, ((d.v563462 : F)⁻¹) ^ d.size j (Fin.castLE hjn k) := by
      rw [hMI w, w181217, w902732 _ _ (Nat.le_add_right s r) j hcol,
        v201175]
    have w269974 : (0 : ℝ) < d.v563462 := Nat.cast_pos.mpr (w627796 d)
    have hP : w.1 (∏ k : Fin j, ((d.v563462 : F)⁻¹) ^ d.size j (Fin.castLE hjn k)) =
        Real.exp (-(Q * d.w220600)) := by
      have hs : w.1 ((d.v563462 : F)⁻¹) = (d.v563462 : ℝ)⁻¹ := by
        rw [map_inv₀]; exact congrArg _ (w.map_natCast _)
      rw [map_prod, hQ, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, hs, w329416.w220600, ← mul_neg, ← Real.log_inv, Real.exp_nat_mul,
        Real.exp_log (inv_pos.mpr w269974)]
    rw [hlead, map_mul, hP] at hle
    have hb : Real.exp (w523171 w) = w.1 (lead (d.w326119 ch (d.w568087 w) j)
        (w399883 w.1 (d.w326119 ch (d.w568087 w) j)) ⟨j, by omega⟩) := by
      rw [w446975]; exact Real.exp_log (w.1.pos ((hI w).1 _))
    have h2 : Real.exp ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2) = 2 ^ (s + r) ^ 2 := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [Real.exp_add, Real.exp_add, h2, hb]
    calc w (lead d.ν τ j)
        = w.1 (lead d.ν τ j) * Real.exp (-(Q * d.w220600)) * Real.exp (Q * d.w220600) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have w708111 := hMin.2.2.2.2 j T lF _ hfin hinf
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at w708111
  have w354342 : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + w523171 w + Q * d.w220600) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w523171 w +
        finrank ℚ F * ((((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 + Q * d.w220600) := by
    rw [← hm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hsplit := w845182 (fun k => (d.size j k : ℝ) * d.w220600) j hjn
  have hQs : ∑ k : Fin j, (d.size j (Fin.castLE hjn k) : ℝ) * d.w220600 = Q * d.w220600 := by
    rw [hQ, Finset.sum_mul]
  rw [hQs] at hsplit
  rw [w169087]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [w354342] at w708111
  rw [hsplit] at hN
  linarith

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module
open w351061 (ht)

namespace w361406

variable {F : Type} [Field F] [NumberField F]

theorem w706914 (S : Finset (FinitePlace F)) {y : F} (hy : y ≠ 0) :
    ∑ w ∈ S, |Real.log (w y)| ≤ 2 * Height.logHeight₁ y := by
  have key : ∀ z : F, z ≠ 0 → ∑ w ∈ S, Real.posLog (w z) ≤ Height.logHeight₁ z := by
    intro z hz
    classical
    have hfin : (Function.support fun w : FinitePlace F => Real.posLog (w z)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hz).subset ?_
      intro w hw
      simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
      intro h1
      exact hw (by rw [h1]; simp)
    have h1 : ∑ w ∈ S, Real.posLog (w z) ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w z) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S ∪ hfin.toFinset) (by
        intro w hw; simpa using Or.inr hw)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Real.posLog_nonneg)
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    linarith
  have e : ∑ w ∈ S, |Real.log (w y)| =
      ∑ w ∈ S, Real.posLog (w y) + ∑ w ∈ S, Real.posLog (w y⁻¹) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.abs_log_eq_posLog_add_posLog_inv, map_inv₀]
  rw [e, two_mul]
  have := key y hy
  have := key y⁻¹ (inv_ne_zero hy)
  rw [Height.logHeight₁_inv] at this
  linarith

theorem w105308 (w : FinitePlace F) {y u : F} (hy : y ≠ 0) (hu : u ≠ 0) {e : ℤ}
    (he : e ≠ 0) (h₁ : w (y * u ^ (-e)) ≤ 1) (h₂ : w (u ^ e / y) ≤ 1) :
    -Real.log (w u) ≤ |Real.log (w y)| := by
  have hy' : 0 < w y := w.pos_iff.mpr hy
  have hu' : 0 < w u := w.pos_iff.mpr hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have l₁ := Real.log_le_log (by positivity) h₁
  have l₂ := Real.log_le_log (by positivity) h₂
  rw [Real.log_one, Real.log_mul hy'.ne' (zpow_pos hu' _).ne', Real.log_zpow] at l₁
  rw [Real.log_one, Real.log_div (zpow_pos hu' _).ne' hy'.ne', Real.log_zpow] at l₂
  have w463900 : Real.log (w y) = e * Real.log (w u) := by push_cast at l₁; linarith
  have hE : (1 : ℝ) ≤ |(e : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
  rw [w463900, abs_mul]
  calc -Real.log (w u) ≤ |Real.log (w u)| := neg_le_abs _
    _ = 1 * |Real.log (w u)| := (one_mul _).symm
    _ ≤ |(e : ℝ)| * |Real.log (w u)| := mul_le_mul_of_nonneg_right hE (abs_nonneg _)

end w361406

open w361406 in
theorem w606321 : w361406 := by
  intro F ι _ _ _ _ K D W x J u w568087 κ₁ S hx hK
  obtain ⟨hu, -, h1, -⟩ := hK
  have hloc : ∀ w ∈ S.filter (fun w => (κ₁ w).kind = 1),
      -Real.log (w (u false)) ≤ ∑ l, |Real.log (w (x l))| := by
    intro w hw
    have hk := (Finset.mem_filter.mp hw).2
    obtain ⟨⟨-, -, w068746⟩, -, -, -, hb, -⟩ := h1 w
    obtain ⟨b₁, b₂⟩ := hb (κ₁ w).i₀
    calc -Real.log (w (u false)) ≤ |Real.log (w (x (κ₁ w).i₀))| :=
          w105308 w (hx _) (hu false).1 (w068746 hk) b₁ (by simpa [hk] using b₂)
      _ ≤ ∑ l, |Real.log (w (x l))| :=
          Finset.single_le_sum (f := fun l => |Real.log (w (x l))|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false)))
      = ∑ w ∈ S with (κ₁ w).kind = 1, -Real.log (w (u false)) := by
        rw [Finset.sum_neg_distrib]
    _ ≤ ∑ w ∈ S with (κ₁ w).kind = 1, ∑ l, |Real.log (w (x l))| := Finset.sum_le_sum hloc
    _ ≤ ∑ w ∈ S, ∑ l, |Real.log (w (x l))| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = ∑ l, ∑ w ∈ S, |Real.log (w (x l))| := Finset.sum_comm
    _ ≤ ∑ l, 2 * Height.logHeight₁ (x l) :=
        Finset.sum_le_sum fun l _ => w706914 S (hx l)
    _ = 2 * finrank ℚ F * ∑ l, ht (x l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [w351061.ht]
        field_simp

end w439130.w078010

end
