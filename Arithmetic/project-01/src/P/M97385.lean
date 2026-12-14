module
public import P.M61271
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix
open scoped Nat

section w199437
variable {R C : Type} [Fintype R] [Fintype C]

theorem w683796 {ι : Type} [Fintype ι] (u v : ι → ℤ) {X Y : ℤ} (hu : ∀ i, |u i| ≤ X)
    (w573381 : ∀ i, |v i| ≤ Y) : |u ⬝ᵥ v| ≤ card ι * (X * Y) := by
  calc |u ⬝ᵥ v| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, X * Y := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hu i) (w573381 i) (abs_nonneg _) ((abs_nonneg _).trans (hu i))
    _ = card ι * (X * Y) := by simp [Finset.card_univ]

theorem w830701 (M : Matrix R C ℤ) (c : R → ℤ) {r n B : ℕ} (hr : card R ≤ r) (hn : card C ≤ n)
    (hM : ∀ i j, (M i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B)
    (w050337 : ∃ v : C → ℚ, M.map (Int.castRingHom ℚ) *ᵥ v = Int.castRingHom ℚ ∘ c) :
    ∃ (N : ℕ) (w : C → ℤ), 0 < N ∧ N ≤ n ! * (r * B * B + 1) ^ n ∧
      (∀ j, (w j).natAbs ≤ n * (n * (n ! * (r * B * B + 1) ^ n * (r * B * B + 1)))) ∧
      M *ᵥ w = (N : ℤ) • c := by
  classical
  obtain ⟨v, w573381⟩ := w050337
  set f := Int.castRingHom ℚ with hf
  let col : C → R → ℚ := fun j i => f (M i j)
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hκ : card κ ≤ n := (Fintype.card_le_of_injective a ha).trans hn
  let Q : Matrix C κ ℤ := Matrix.of fun j s => if a s = j then 1 else 0
  let P : Matrix R κ ℤ := M * Q
  have hP : ∀ i s, P i s = M i (a s) := by
    intro i s; simp [P, Q, Matrix.mul_apply]
  let Γ : Matrix κ κ ℤ := Pᵀ * P
  have w565318 : ∀ {X Y : Type} [Fintype Y] (A : Matrix X Y ℤ) (u : Y → ℤ),
      f ∘ (A *ᵥ u) = A.map f *ᵥ (f ∘ u) := fun A u => funext fun i => RingHom.map_mulVec f A u i
  have w398441 : ∀ u : κ → ℚ, P.map f *ᵥ u = ∑ s, u s • col (a s) := by
    intro u; ext i; simp [mulVec, dotProduct, Finset.sum_apply, hP, col, mul_comm]
  have w610718 : M.map f *ᵥ v = ∑ j, v j • col j := by
    ext i; simp [mulVec, dotProduct, Finset.sum_apply, col, mul_comm]
  obtain ⟨y, hy⟩ : ∃ y : κ → ℚ, P.map f *ᵥ y = f ∘ c := by
    have hmem : f ∘ c ∈ Submodule.span ℚ (Set.range (col ∘ a)) := by
      rw [w477261, ← w573381, w610718]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
    exact ⟨y, by rw [w398441]; exact hy⟩
  have hΓ : Γ.map f = (P.map f)ᵀ * P.map f := by simp [Γ, Matrix.map_mul, Matrix.transpose_map]
  have w025206 : (Γ.map f).det = f Γ.det := by rw [RingHom.map_det]; rfl
  have w557112 : Γ.det ≠ 0 := by
    intro h0
    have w918091 : (Γ.map f).det = 0 := by rw [w025206, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 w918091
    have w577635 : P.map f *ᵥ u = 0 := by
      have h1 : (P.map f *ᵥ u) ⬝ᵥ (P.map f *ᵥ u) = 0 := by
        have h2 : u ⬝ᵥ (Γ.map f *ᵥ u) = 0 := by rw [hu, dotProduct_zero]
        rwa [hΓ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h2
      exact dotProduct_self_eq_zero.1 h1
    rw [w398441] at w577635
    exact hu0 (funext (Fintype.linearIndependent_iff.1 hli u w577635))
  let ws : κ → ℤ := Γ.adjugate *ᵥ (Pᵀ *ᵥ c)
  have hadj : Γ.adjugate.map f = (Γ.map f).adjugate := RingHom.map_adjugate f Γ
  have w578221 : f ∘ ws = f Γ.det • y := by
    rw [w565318, w565318, hadj, Matrix.transpose_map, ← hy, mulVec_mulVec y (P.map f)ᵀ, ← hΓ, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec, w025206]
  have hws : P *ᵥ ws = Γ.det • c := by
    have h1 : f ∘ (P *ᵥ ws) = f ∘ (Γ.det • c) := by
      rw [w565318, w578221, mulVec_smul, hy]
      ext i; simp
    funext i
    exact Int.cast_injective (congrFun h1 i)
  set E : ℕ := r * B * B + 1 with hE
  have habs : ∀ {x : ℤ} {b : ℕ}, x.natAbs ≤ b → |x| ≤ (b : ℤ) := fun h => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have w083233 : ∀ {x : ℤ} {b : ℕ}, |x| ≤ (b : ℤ) → x.natAbs ≤ b := fun h => by
    rw [Int.abs_eq_natAbs] at h; exact_mod_cast h
  have w896349 : ∀ i s, |P i s| ≤ (B : ℤ) := fun i s => by rw [hP]; exact habs (hM _ _)
  have w789212 : (card R : ℤ) * ((B : ℤ) * B) ≤ E := by
    have : (card R : ℤ) ≤ r := by exact_mod_cast hr
    push_cast [hE]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) B) (Nat.cast_nonneg (α := ℤ) B)]
  have w575073 : ∀ s t, |Γ s t| ≤ (E : ℤ) := fun s t => by
    change |(Pᵀ * P) s t| ≤ _
    rw [Matrix.mul_apply']
    exact (w683796 _ _ (fun i => w896349 i s) (fun i => w896349 i t)).trans w789212
  have w759746 : ∀ s, |(Pᵀ *ᵥ c) s| ≤ (E : ℤ) := fun s =>
    (w683796 (fun i => P i s) c (fun i => w896349 i s) (fun i => habs (hc i))).trans w789212
  have w400209 : (1 : ℤ) ≤ E := by rw [hE]; exact_mod_cast Nat.le_add_left 1 _
  have w437969 : ∀ X : Matrix κ κ ℤ, (∀ s t, |X s t| ≤ E) → |X.det| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro X hX
    refine (Matrix.det_le (abv := AbsoluteValue.abs) hX).trans ?_
    rw [nsmul_eq_mul]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hκ) (pow_le_pow_right₀ w400209 hκ) (by positivity)
      (by positivity)
  have w085993 : ∀ s t, |Γ.adjugate s t| ≤ ((n ! * E ^ n : ℕ) : ℤ) := by
    intro s t
    rw [adjugate_apply]
    refine w437969 _ fun i j => ?_
    rcases eq_or_ne i t with rfl | hi
    · rw [updateRow_self]
      rcases eq_or_ne j s with rfl | hj
      · simpa using w400209
      · simp [hj]
    · rw [updateRow_ne hi]; exact w575073 i j
  have w638081 : ∀ s, |ws s| ≤ ((n * (n ! * E ^ n * E) : ℕ) : ℤ) := fun s => by
    refine (w683796 (fun t => Γ.adjugate s t) _ (w085993 s) w759746).trans ?_
    have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
    push_cast
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hwb : ∀ j, |(Q *ᵥ ws) j| ≤ ((n * (n * (n ! * E ^ n * E)) : ℕ) : ℤ) := fun j => by
    refine (w683796 (fun s => Q j s) ws (X := 1) (fun s => ?_) w638081).trans ?_
    · simp only [Q, of_apply]; split_ifs <;> simp
    · have : (card κ : ℤ) ≤ n := by exact_mod_cast hκ
      push_cast
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right this (by positivity)
  refine ⟨Γ.det.natAbs, Γ.det.sign • (Q *ᵥ ws), Int.natAbs_pos.2 w557112, w083233 (w437969 Γ w575073), fun j => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero w557112, one_mul]
    exact w083233 (hwb j)
  · rw [mulVec_smul, mulVec_mulVec, hws, smul_smul, Int.sign_mul_self_eq_natAbs]
end w199437

theorem w801663 {σ : Type} (d : σ →₀ ℕ) (i : σ) : d i ≤ d.sum fun _ e => e := by
  classical
  by_cases hi : i ∈ d.support
  · exact Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.1 hi]

section w726184
variable {σ : Type} [Fintype σ]

open Classical in
def w174487 (σ : Type) [Fintype σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => k)).filter fun d => (d.sum fun _ e => e) ≤ k

theorem w651605 {k : ℕ} {d : σ →₀ ℕ} : d ∈ w174487 σ k ↔ (d.sum fun _ e => e) ≤ k := by
  simp only [w174487, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  rw [Finsupp.le_def]
  intro i
  simpa using (w801663 d i).trans h

theorem w117656 (k : ℕ) : (w174487 σ k).card ≤ (k + 1) ^ card σ := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  calc _ ≤ (k + 1) ^ (Finsupp.equivFunOnFinite.symm fun _ : σ => k).support.card :=
        Finset.prod_le_pow_card _ _ _ fun i _ => by simp
    _ ≤ (k + 1) ^ card σ := Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.card_le_univ _)

variable {R : Type} [CommRing R] {μ ι : Type}

def v139867 (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    Matrix (μ × w174487 σ E) (ι × w174487 σ D) R :=
  Matrix.of fun p q => if (q.2 : σ →₀ ℕ) ≤ p.2 then (A p.1 q.1).coeff (p.2 - q.2) else 0

def w581235 (D : ℕ) (w : ι × w174487 σ D → R) : ι → MvPolynomial σ R :=
  fun i => ∑ d : w174487 σ D, monomial (d : σ →₀ ℕ) (w (i, d))

theorem w395725 (D : ℕ) (w : ι × w174487 σ D → R) (i : ι) (d : σ →₀ ℕ) :
    (w581235 D w i).coeff d = if h : d ∈ w174487 σ D then w (i, ⟨d, h⟩) else 0 := by
  classical
  simp only [w581235, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨d, h⟩]
    · simp
    · intro d' hd'
      have : (d' : σ →₀ ℕ) ≠ d := fun e => hd' (Subtype.ext e)
      simp [this]
  · refine Finset.sum_eq_zero fun d' _ => ?_
    have : (d' : σ →₀ ℕ) ≠ d := fun e => h (e ▸ d'.2)
    simp [this]

theorem w817873 (D : ℕ) (w : ι × w174487 σ D → R) (i : ι) :
    (w581235 D w i).totalDegree ≤ D :=
  totalDegree_finsetSum_le fun d _ => (totalDegree_monomial_le _ _).trans (w651605.1 d.2)

theorem w817464 (D : ℕ) (x : ι → MvPolynomial σ R) (hx : ∀ i, (x i).totalDegree ≤ D) :
    w581235 D (fun q => (x q.1).coeff q.2) = x := by
  funext i
  ext d
  rw [w395725]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_totalDegree_lt ((hx i).trans_lt ?_)).symm
    rw [w651605, not_le] at h
    exact h

theorem w450921 [Fintype ι] (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) (w : ι × w174487 σ D → R)
    (m : μ) (e : w174487 σ E) : ((A *ᵥ w581235 D w) m).coeff e = (v139867 A D E *ᵥ w) (m, e) := by
  simp [mulVec, dotProduct, w581235, Finset.mul_sum, coeff_mul_monomial', v139867,
    Fintype.sum_prod_type]

theorem w775343 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix μ ι (MvPolynomial σ R)) (D E : ℕ) :
    v139867 (A.map (map f)) D E = (v139867 A D E).map f := by
  ext p q
  simp only [v139867, of_apply, map_apply, coeff_map]
  split_ifs <;> simp

end w726184

theorem w775949 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (h : v992012 g p) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ 2 ^ g := by
  classical
  by_cases ha : a ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
  · simp [notMem_support_iff.1 ha]

theorem w726331 {G G' : ℕ → ℕ} (hL : Lift G G') {g β D P Q E : ℕ} (hβ : β ≤ G g) (hD : D = g + β)
    (hP : P = (D + g + 1) ^ g) (hQ : Q = g * P) (hE : E = Q * 2 ^ g * 2 ^ g + 1) :
    D ≤ G' g ∧ Q ! * E ^ Q ≤ G' g ∧ P * (Q * (Q * (Q ! * E ^ Q * E))) ≤ G' g := by
  subst hD hP hQ hE
  have h := hL.1
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : β ≤ G^[1] g := by simpa using hβ
  have w750152 : g + β ≤ G^[2] g := h.v707039 (h.up h0 (by norm_num)) h1
  have w313712 : 1 ≤ G^[2] g := le_trans (by norm_num) (h.w397981 g)
  have w105040 : g + β + g ≤ G^[3] g := h.v707039 w750152 (h.up h0 (by norm_num))
  have w289647 : g + β + g + 1 ≤ G^[4] g := h.v707039 w105040 (h.up w313712 (by norm_num))
  have w460004 : (g + β + g + 1) ^ g ≤ G^[5] g := h.v049081 w289647 (h.up h0 (by norm_num))
  have w596838 : g * (g + β + g + 1) ^ g ≤ G^[6] g := h.v904578 (h.up h0 (by norm_num)) w460004
  have hB : 2 ^ g ≤ G^[1] g := h.w089393 h0
  have h7 := h.v904578 w596838 (h.up hB (by norm_num))
  have w376869 := h.v904578 h7 (h.up hB (by norm_num))
  have w953941 := h.v707039 w376869 (h.up w313712 (by norm_num))
  have hF := h.v435866 w596838
  have w089491 := h.v049081 w953941 (h.up w596838 (by norm_num))
  have hN := h.v904578 (h.up hF (by norm_num)) w089491
  have h12 := h.v904578 hN (h.up w953941 (by norm_num))
  have h13 := h.v904578 (h.up w596838 (by norm_num)) h12
  have w428469 := h.v904578 (h.up w596838 (by norm_num)) h13
  have w147580 := h.v904578 (h.up w460004 (by norm_num)) w428469
  exact ⟨hL.le w750152 (by norm_num), hL.le hN (by norm_num), hL.le w147580 (by norm_num)⟩

theorem w751233 : w885431 := by
  intro hH G G' hL w498103 g σ μ ι _ _ _ A b hA hb w050337
  classical
  obtain ⟨hcard, w914168⟩ := hA
  have w428092 : ∀ p : MvPolynomial σ ℤ, (w110843 ℚ p).totalDegree ≤ p.totalDegree := fun p =>
    Finset.sup_mono (support_map_subset (Int.castRingHom ℚ) p)
  have hβ : w565234 (card σ) g ≤ G g := w498103 _ _ (by omega)
  obtain ⟨x, hx⟩ := w050337
  obtain ⟨x', w038371, w419655⟩ := (hH g ℚ σ μ ι (A.map (w110843 ℚ)) (by omega)
    (fun m i => (w428092 _).trans (w914168 m i).1)).2 x g fun m => by
      rw [hx]; exact (w428092 _).trans (hb m).1
  obtain ⟨D, hD⟩ : ∃ D, D = g + w565234 (card σ) g := ⟨_, rfl⟩
  rw [← hD] at w419655
  obtain ⟨P, hP⟩ : ∃ P, P = (D + g + 1) ^ g := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * P := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Q * 2 ^ g * 2 ^ g + 1 := ⟨_, rfl⟩
  obtain ⟨w348618, w729679, w886785⟩ := w726331 hL hβ hD hP hQ hE
  have w585466 : ∀ k ≤ D + g, card (w174487 σ k) ≤ P := fun k hk => by
    rw [Fintype.card_coe, hP]
    exact (w117656 k).trans ((Nat.pow_le_pow_left (show k + 1 ≤ D + g + 1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  let c : μ × w174487 σ (D + g) → ℤ := fun p => (b p.1).coeff p.2
  obtain ⟨N, w, w595136, hN, hw, w869803⟩ := w830701 (v139867 A D (D + g)) c (r := Q) (n := Q)
    (B := 2 ^ g) (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (w585466 _ le_rfl))
    (by rw [Fintype.card_prod, hQ]; exact Nat.mul_le_mul (by omega) (w585466 _ (by omega)))
    (fun p q => by
      simp only [v139867, of_apply]
      split_ifs
      · exact w775949 (w914168 _ _) _
      · simp)
    (fun p => w775949 (hb _) _)
    ⟨fun q => (x' q.1).coeff q.2, by
      ext ⟨m, e⟩
      rw [← w775343, ← w450921, w817464 D x' w419655, w038371, hx]
      simp [c, coeff_map]⟩
  simp only [← hE] at hN hw
  refine ⟨N, w581235 D w, w595136, w729679.trans' hN, fun i => ⟨(w817873 D w i).trans w348618, ?_⟩, ?_⟩
  · have hsub : (w581235 D w i).support ⊆ w174487 σ D := fun d hd => by
      rw [mem_support_iff, w395725] at hd
      by_contra h
      exact hd (by simp [h])
    calc ∑ a ∈ (w581235 D w i).support, ((w581235 D w i).coeff a).natAbs
        ≤ ∑ a ∈ w174487 σ D, ((w581235 D w i).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ ∑ _a ∈ w174487 σ D, Q * (Q * (Q ! * E ^ Q * E)) :=
          Finset.sum_le_sum fun a ha => by simp only [w395725, ha, ↓reduceDIte]; exact hw _
      _ ≤ P * (Q * (Q * (Q ! * E ^ Q * E))) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by simpa using w585466 D (by omega))
      _ ≤ G' g := w886785
      _ ≤ 2 ^ G' g := (G' g).lt_two_pow_self.le
  · funext m
    ext e
    by_cases he : e ∈ w174487 σ (D + g)
    · rw [w450921 A D (D + g) w m ⟨e, he⟩, w869803]
      rw [Pi.smul_apply, Pi.smul_apply, coeff_smul]
      simp [c]
    · have hlt : D + g < ∑ i ∈ e.support, e i := by
        rw [w651605, not_le] at he
        exact he
      have hAx : ((A *ᵥ w581235 D w) m).totalDegree ≤ D + g :=
        totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
          have := (w914168 m i).1
          have := w817873 D w i
          beta_reduce
          omega)
      rw [coeff_eq_zero_of_totalDegree_lt (hAx.trans_lt hlt), Pi.smul_apply, coeff_smul,
        coeff_eq_zero_of_totalDegree_lt (((hb m).1.trans (by omega)).trans_lt hlt), smul_zero]

end w439130.w364882
