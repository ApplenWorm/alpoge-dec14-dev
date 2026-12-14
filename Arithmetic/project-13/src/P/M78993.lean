import P.M83760

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : v963597 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

omit [Field k] in
theorem w932281 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x w : ι → k) (n : ι) :
    ∑ l, aeval x (pderiv l (X n : MvPolynomial ι ℤ)) * w l = w n := by
  simp [pderiv_X, Pi.single_apply]

omit [Field k] in
theorem w961138 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x w : ι → k) (n : ι) :
    w012267 c x w (X (.inr n) : MvPolynomial (γ ⊕ ι) ℤ) = w n := by
  classical
  simp [w012267, pderiv_X, Pi.single_apply]

theorem w718545 (c : 𝓛.γ → k) (w : w067722 𝓛 a ξ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) :
    w012267 c (v779970 𝓛 a ξ) w (lift 𝓛 a ξ P) =
      ∑ m, w021680 c a (pderiv (.inr m) P) * ∑ l,
          aeval (v779970 𝓛 a ξ) (pderiv l (v724479 𝓛 a ξ m)) * w l := by
  classical
  have w573381 : (fun n => w021680 c (v779970 𝓛 a ξ)
      (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) n :
          MvPolynomial _ ℤ)) =
      Sum.elim c a := by
    simp only [w276559]
    exact w607146 𝓛 a ξ c
  rw [lift, w235620, w573381, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, w605689, mul_zero, Finset.sum_const_zero,
      zero_add,
    w805932, w276559]

theorem w704896 {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (w573381 : ∀ i j, v i (𝓛.e j) = if i = j then 1 else 0)
    (i : Fin 𝓛.s) (m : Fin d) :
    ∑ l, aeval (v779970 𝓛 a ξ) (pderiv l (v724479 𝓛 a ξ m)) * v466447 𝓛 a ξ v i l = v i m := by
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937, w932281, w573381]
    rfl
  · rw [w455121 𝓛 a ξ ⟨m, h⟩]
    simp only [map_sub, pderiv_C, sub_zero, w149666, w932281, v466447, Sum.elim_inr,
      Equiv.apply_symm_apply, w343261]

theorem w335160 (c : 𝓛.γ → k) (Q : MvPolynomial (Fin d) ℤ) (m : Fin d) :
    w021680 c a (pderiv (.inr m) (rename .inr Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ)) =
        aeval a (pderiv m Q) := by
  rw [pderiv_rename Sum.inr_injective, w276559, aeval_rename]
  rfl

theorem w296093 (c : 𝓛.γ → k) {v : Matrix (Fin 𝓛.s) (Fin d) k}
    (w573381 : w397901 𝓛 c a v)
    (i : Fin 𝓛.s) (δ : v262029 𝓛 a ξ) : w012267 c (v779970 𝓛 a ξ) (v466447 𝓛 a ξ v i)
        (w215121 𝓛 a ξ δ) = 0 := by
  classical
  rcases δ with u | _ | z
  · rw [w215121, w718545]
    simp only [w704896 ξ w573381.1]
    exact w573381.2 i u.1 u.2
  · rw [w215121, w234530, w897459, w149666, rename_X, w961138]
    simp [v466447, w343261]
  · rw [w215121, w234530, w718545, w149666, rename_X, w961138]
    simp only [w704896 ξ w573381.1, w335160]
    simp [v466447, w343261]

end w439130.v274497.w724930

end

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497.w205963
open w439130.V.w214750.v126221 (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : v963597 (Fin d) 0} {a : Fin d → k}
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def w189712 (c : 𝓛.γ → k) : Matrix (v262029 𝓛 a ξ) (v262029 𝓛 a ξ) k :=
  fun δ δ' => w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr ((v842903 𝓛 a ξ).symm δ'))) (w215121 𝓛 a ξ δ))

omit [Field k] in
theorem w250388 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k)
    (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem w843931 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k)
    (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w012267 c x (fun l => if l = n then 1 else 0) P =
        w021680 c x (pderiv (.inr n) P) := by
  simp [w012267]

theorem w621994 (m : Fin d) (u : w286111 𝓛) :
    aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm (.inl u))) (v724479 𝓛 a ξ m)) = if m =
        u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have w713276 : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ w976230 𝓛 j)
    rw [w071937, pderiv_X, if_neg w713276]
    simp [Pi.single_apply]
  · rw [w455121 𝓛 a ξ ⟨m, h⟩, w149666]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq,
        Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem w010400 (m : Fin d) (ε : Unit ⊕ w689974 a ξ) :
    aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm (.inr ε))) (v724479 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937, pderiv_X]
    simp [Pi.single_apply]
  · rw [w455121 𝓛 a ξ ⟨m, h⟩, w149666]
    simp [pderiv_X, Pi.single_apply]

theorem w694818 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : v262029 𝓛 a ξ) :
    w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr ((v842903 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, w021680 c a (pderiv (.inr m) P) *
        aeval (v779970 𝓛 a ξ) (pderiv (.inr ((v842903 𝓛 a ξ).symm δ)) (v724479 𝓛 a ξ m)) := by
  classical
  rw [← w843931, w718545]
  simp only [w250388]

theorem w461722 (c : 𝓛.γ → k) (u u' : w286111 𝓛) :
    w189712 (a := a) ξ c (.inl u) (.inl u') = w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [w189712, w215121, w694818]
  simp only [w621994, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem w202763 (c : 𝓛.γ → k) (u : w286111 𝓛) (ε : Unit ⊕ w689974 a ξ) :
    w189712 (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [w189712, w215121, w694818]
  simp [w010400]

theorem w199626 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ w689974 a ξ) :
    w189712 (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [w189712, w215121, w149666, rename_X, map_sub, pderiv_X, Pi.single_apply,
        Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [w189712, w215121, map_sub, map_sub, w694818]
    simp only [w010400, mul_zero, Finset.sum_const_zero, sub_zero, w149666,
        rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem w947018 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) :
    (Matrix.of fun u u' : w286111 𝓛 => w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, w869803⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩)
      (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun w869803 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [w021125, w164211, dif_neg u.2, mul_comm]

theorem w034253 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) :
    (w189712 (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (w189712 (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact w202763 ξ c u ε
  have w209487 : (w189712 (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, w199626, Matrix.one_apply]
  have w206190 : (w189712 (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : w286111 𝓛 =>
      w021680 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact w461722 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (w189712 (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂,
      w209487, Matrix.det_one, mul_one,
    w206190]
  exact w947018 c hS

theorem w205948 (c : 𝓛.γ → k) (i j : Fin (v301926 𝓛 a ξ)) :
    aeval (v779970 𝓛 a ξ) (pderiv (Sum.inr j : w067722 𝓛 a ξ)
        (subst c (w215121 𝓛 a ξ (v842903 𝓛 a ξ i)))) =
      w021680 c (v779970 𝓛 a ξ) (pderiv (.inr (.inr j)) (w215121 𝓛 a ξ (v842903 𝓛 a ξ i))) := by
  classical
  rw [w021125, w164211]

theorem w529305 (c : 𝓛.γ → k) (hS : w960950 𝓛 c a) :
    aeval (v779970 𝓛 a ξ) (w439130.V.v817492.v882934 fun j => subst c ((w213036 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [w439130.V.v817492.v882934, AlgHom.map_det]
  have hE : (aeval (v779970 𝓛 a ξ)).mapMatrix
      (Matrix.of fun i j => pderiv (.inr j) (subst c ((w213036 𝓛 a ξ).ρ i))) =
      (w189712 (a := a) ξ c).submatrix (v842903 𝓛 a ξ) (v842903 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
        w189712,
      Equiv.symm_apply_apply]
    exact w205948 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact w034253 ξ c hS

end w439130.v274497.w724930

end

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w966260.w930355

theorem w945582 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem w294053 {σ : Type} (P Q : MvPolynomial σ ℤ) : w526300 (P - Q) ≤
    w526300 P + w526300 Q := by
  rw [sub_eq_add_neg]
  exact (w187810 _ _).trans (by rw [w423254])

theorem w354196 {σ : Type} (n : σ) : v721114 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, w289370]
  norm_num

theorem w363123 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) :
    v721114 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (w294053 _ _).trans ?_⟩
  rw [X, C_apply, w289370, w289370]
  norm_num
  omega

theorem w459499 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, v721114 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : v992012 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ w526300 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (w336911 Φ hΦ m _).1.trans (hm m hm'))
  · refine (w856059 _ _).trans ?_
    calc ∑ m ∈ P.support, w526300 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (w336911 Φ hΦ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : v963597 (Fin d) 0) (a : Fin d → k)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem w301810 (l : Fin d) : v721114 2 1 (v724479 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937]
    exact w354196 _
  · rw [w455121 𝓛 a ξ ⟨l, h⟩, w149666]
    exact w363123 _ (w799730 a l)

theorem w407109 (m : 𝓛.γ ⊕ Fin d) :
    v721114 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact w354196 _
  · have h := w301810 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans
        h.1, by rw [Sum.elim_inr, w945582 Sum.inr_injective]; exact h.2⟩

theorem w997164 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : v992012 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ w526300 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  w459499 _ (w407109 𝓛 a ξ) hP

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ}
    (hP : v992012 b P) : v992012 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (w945582 hf P).trans_le hP.2⟩

theorem w022237 {g e : ℕ} (hg : 𝓛.v074912 g) (w135836 : e ≤ g) (hξ : ∀ i, v992012 e (ξ i))
    (δ : v262029 𝓛 a ξ) :
    v992012 (2 * g + 1) (w215121 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := w997164 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [w215121, w149666, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (w294053 _ _).trans ?_⟩
    rw [X, w289370, w775602]
    omega
  · have h := w997164 𝓛 a ξ (w903527 Sum.inr_injective (hξ z.1))
    rw [w215121, w149666, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        (h.1.trans (by omega))),
      (w294053 _ _).trans ?_⟩
    rw [X, w289370]
    have := (h.2.trans (h2 e w135836))
    simp only [Int.natAbs_one]
    omega

theorem w661206 {g e : ℕ} (hg : 𝓛.v074912 g) (w135836 : e ≤ g) (hξ : ∀ i, v992012 e (ξ i)) :
    (w213036 𝓛 a ξ).v074912 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [w213036], by simp [w213036]⟩,
    fun j => w022237 𝓛 a ξ hg w135836 hξ (v842903 𝓛 a ξ j)⟩

theorem w463871 {e : ℕ} (he : 0 < e) (hξ : ∀ i, v992012 e (ξ i)) (l : w067722 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, v992012 e P ∧ v779970 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [v779970]⟩
    have := (w354196 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [v779970, Sum.elim_inr]
    rcases v842903 𝓛 a ξ j with u | _ | z
    · have hs := w363123 u.1 (t := -shift a u.1) (by simpa using w799730 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [w540482]
    · exact ⟨1, ⟨by simp, by rw [← w526300, w775602]; exact Nat.one_le_two_pow⟩, by
          simp [w540482]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end w439130.v274497.w724930

end
