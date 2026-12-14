import P.M25056

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

namespace w442852

theorem w276559 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    w002467 c x P = aeval (Sum.elim c x) P := by
  rw [w002467, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem w164211 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (w408800.v126221.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add q q' hq hq' => simp only [w408800.v126221.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [w408800.v126221.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem w021125 {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (w408800.v126221.subst c q) = w408800.v126221.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add q q' hq hq' => simp only [w408800.v126221.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [w408800.v126221.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem w349370 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (w408800.v126221.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [w021125, w164211]

theorem w326829 (hB : w450958) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : w913216 g w y) : w913216 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem w231464 (hB : w450958) {τ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem w954167 (hB : w450958) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : v992012 g P) (i : τ) :
    v992012 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem w903527 (hB : w450958) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : v992012 g P)
    (f : τ → τ') : v992012 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem w796358 (hB : w450958) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    v992012 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact w231464 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : v963597 σ r)

def w265989 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def w573722 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def w237255 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def w934174 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem w454819 {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (w552858 : 𝓛.w588642 x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with w513829
  have w557112 : J.det ≠ 0 := by
    have h := w552858.w746881
    rw [v882934, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [w513829, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [w349370]
  have w573381 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, w513829, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 w573381
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem w277150 (hB : w450958) {g : ℕ} (hS : 𝓛.v074912 g) (a l : σ ⊕ Fin r) :
    v992012 (2 * g) (w265989 𝓛 a l) := by
  rcases a with j | i
  · simp only [w265989, Matrix.of_apply, Sum.elim_inl]
    exact w796358 hB _ _
  · exact w954167 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem w603121 (hB : w450958) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    v992012 (2 * g) (w573722 𝓛 i a) := by
  rcases a with j | i'
  · exact w796358 hB _ _
  · exact w231464 hB _

omit [Fintype σ] in
theorem w063583 (hB : w450958) {g : ℕ} (hS : 𝓛.v074912 g) (a l : σ ⊕ Fin r) :
    v992012 (2 * g) (w237255 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact w796358 hB _ _
    · simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact w903527 hB (w954167 hB (hS.2.1 j) (.inr l')) _
      · exact w231464 hB _
  · exact w954167 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem w925785 (hB : w450958) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    v992012 (2 * g) (w934174 𝓛 k a) := by
  rcases a with j | i'
  · exact w796358 hB _ _
  · exact w231464 hB _

theorem w529399 (w552858 : 𝓛.w588642 x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (w265989 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (w573722 𝓛 i a) := by
  rcases a with j | i'
  · simp [w265989, w573722, apply_ite, w552858.dual i j]
  · simpa [w265989, w573722, w276559] using w552858.tangent i i'

theorem w477257 (w552858 : 𝓛.w588642 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (w265989 𝓛 a l) * u l = 0) : u = 0 := by
  refine w454819 𝓛 w552858 u (fun j => ?_) (fun i => ?_)
  · simpa [w265989, apply_ite] using hu (.inl j)
  · simpa only [w265989, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem w312213 (w552858 : 𝓛.w588642 x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (w237255 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (w934174 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [w237255, w934174, apply_ite, w552858.w108307 k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have w713276 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (w552858.w717806 k).2 j hj
      simp only [w276559] at h
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [w934174, w713276, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [w237255, w934174, w276559] using (w552858.w717806 k).1 i'

theorem w859969 (w552858 : 𝓛.w588642 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (w237255 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine w552858.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [w237255, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [w349370, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact w454819 𝓛 w552858 u (fun j => congrFun hσ j)
    (fun i => by simpa only [w237255, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end w442852

open w442852 in
theorem w780225 : w442852 := by
  intro hB hC σ _ _ r g 𝓛 x V A hS w552858 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      w023100 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, w023100]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact w326829 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (w265989 𝓛)
      (w573722 𝓛 i) (V i) (w277150 hB hS) (w603121 hB g i) (w477257 w552858)
          (w529399 w552858 i) l)
  · exact w326829 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (w237255 𝓛)
      (w934174 𝓛 k) (A k) (w063583 hB hS) (w925785 hB g k) (w859969 w552858)
          (w312213 w552858 k) l)

end w403962.w820376.v477383
