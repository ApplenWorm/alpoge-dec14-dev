import Mathlib
import P.M20694

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

variable {L : Type} [Field L]

namespace C

theorem w491101 (G : L[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

theorem w767609 {G : L[X][X]} {p : ℕ} : w166291 G ≤ p ↔ ∀ j, (G.coeff j).natDegree ≤ p := by
  unfold w166291
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j N hN
    have := congrArg (fun f : L[X] => f.coeff j) (h N hN)
    simpa [w491101] using this
  · intro h N hN
    ext j
    simpa [w491101] using h j N hN

theorem w899125 (G : L[X][X]) : w166291 (Bivariate.swap G) = w901615 G := by
  simp [w166291, w901615, Bivariate.swap_swap_apply]

theorem w027406 (G : L[X][X]) : w901615 (Bivariate.swap G) = w166291 G := by
  rfl

theorem w656167 {p q : ℕ} {G : L[X][X]} : Bivariate.swap G ∈ box q p ↔ G ∈ box p q := by
  simp only [box, Set.mem_ofPred_eq, w899125, w027406]
  exact And.comm

theorem w079673 (x y : L) (G : L[X][X]) :
    (Bivariate.swap G).evalEval x y = G.evalEval y x := by
  have h := Bivariate.aevalAeval_swap x y G
  rwa [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h

theorem w457261 {G : L[X][X]} {z : L × L} :
    z ∈ w195482 (Bivariate.swap G) ↔ z.swap ∈ w195482 G := by
  simp only [w195482, Set.mem_ofPred_eq, w079673, Prod.fst_swap, Prod.snd_swap]

theorem w028324 {G H : L[X][X]} : Bivariate.swap G ∣ Bivariate.swap H ↔ G ∣ H := by
  exact map_dvd_iff Bivariate.swap

theorem w568666 {m : ℕ} {w131897 : L[X][X]} : w030724 m (Bivariate.swap w131897) ↔ w030724 m w131897 := by
  unfold w030724
  rw [w899125, w027406, MulEquiv.irreducible_iff (Bivariate.swap (R := L))]
  tauto

theorem w030724.v915263 {m : ℕ} {w131897 : L[X][X]} (h : w030724 m w131897) : w131897 ≠ 0 := h.1.ne_zero

theorem w921013 (G H : L[X][X]) : w166291 (G * H) ≤ w166291 G + w166291 H := by
  unfold w166291
  rw [map_mul]
  exact natDegree_mul_le

theorem w092469 (G H : L[X][X]) : w901615 (G * H) ≤ w901615 G + w901615 H := by
  exact natDegree_mul_le

theorem w713721 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : w166291 (G * H) = w166291 G + w166291 H := by
  have hs : ∀ F : L[X][X], F ≠ 0 → Bivariate.swap F ≠ 0 := by
    intro F hF h
    apply hF
    rw [← Bivariate.swap_swap_apply F, h, map_zero]
  unfold w166291
  rw [map_mul]
  exact natDegree_mul (hs G hG) (hs H hH)

theorem w573631 {G H : L[X][X]} (hG : G ≠ 0) (hH : H ≠ 0) : w901615 (G * H) = w901615 G + w901615 H := by
  exact natDegree_mul hG hH

theorem w580702 {p q p' q' : ℕ} {G H : L[X][X]} (hG : G ∈ box p q) (hH : H ∈ box p' q') :
    G * H ∈ box (p + p') (q + q') := by
  exact ⟨(w921013 G H).trans (add_le_add hG.1 hH.1), (w092469 G H).trans (add_le_add hG.2 hH.2)⟩

theorem w570544 {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (box p q : Set L[X][X]) ⊆ box p' q' := by
  intro G hG
  exact ⟨hG.1.trans hp, hG.2.trans hq⟩

def w870571 (p q : ℕ) : Submodule L L[X][X] where
  carrier := box p q
  add_mem' := by
    intro G H hG hH
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (G + H)).natDegree ≤ p
      rw [map_add]
      exact (natDegree_add_le _ _).trans (max_le hG.1 hH.1)
    · exact (natDegree_add_le _ _).trans (max_le hG.2 hH.2)
  zero_mem' := ⟨by simp [w166291], by simp [w901615]⟩
  smul_mem' := by
    intro c G hG
    refine ⟨?_, ?_⟩
    · show (Bivariate.swap (c • G)).natDegree ≤ p
      rw [map_smul]
      exact (natDegree_smul_le _ _).trans hG.1
    · exact (natDegree_smul_le _ _).trans hG.2

theorem w908613 {p q : ℕ} {G : L[X][X]} : G ∈ w870571 p q ↔ G ∈ box p q := Iff.rfl

theorem w671751 (p q : ℕ) :
    ((w870571 p q : Submodule L L[X][X]) : Set L[X][X]) = box p q := rfl

noncomputable def w495789 (G : L[X][X]) (i j : ℕ) : L := (G.coeff j).coeff i

theorem w274094 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) {i j : ℕ}
    (h : p < i ∨ q < j) : w495789 G i j = 0 := by
  rcases h with h | h
  · exact coeff_eq_zero_of_natDegree_lt ((w767609.mp hG.1 j).trans_lt h)
  · unfold w495789
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG.2 h), coeff_zero]

theorem w811202 {p : ℕ} {f : L[X]} (hf : f.natDegree ≤ p) : (C f : L[X][X]) ∈ box p 0 := by
  refine ⟨?_, by simp [w901615]⟩
  show (Bivariate.swap (C f)).natDegree ≤ p
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]
  exact hf

theorem w644383 {q : ℕ} {f : L[X]} (hf : f.natDegree ≤ q) : (f.map C : L[X][X]) ∈ box 0 q := by
  refine ⟨?_, ?_⟩
  · show (Bivariate.swap (f.map C)).natDegree ≤ 0
    simp [Bivariate.swap_map_C]
  · show (f.map C).natDegree ≤ q
    rw [natDegree_map_eq_of_injective C_injective]
    exact hf

theorem w428806 {f : L[X]} {p : ℕ} (hf : f ∈ degreeLT L (p + 1)) :
    f.natDegree ≤ p :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN =>
    (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hf) N (by exact_mod_cast Nat.succ_le_of_lt hN)

theorem w345925 {G H : L[X][X]} (h : ∀ i j, w495789 G i j = w495789 H i j) : G = H := by
  ext j i
  exact h i j

noncomputable def w743107 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) : L[X][X] :=
  ∑ w842588 ∈ s, monomial w842588.2 (monomial w842588.1 (f w842588))

theorem w261876 (b : ℕ × ℕ) (a : L) (i j : ℕ) :
    w495789 (monomial b.2 (monomial b.1 a)) i j = if b = (i, j) then a else 0 := by
  obtain ⟨w747348, w583709⟩ := b
  unfold w495789
  by_cases h2 : w583709 = j <;> by_cases h1 : w747348 = i <;> simp [coeff_monomial, h1, h2]

theorem w180075 (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → L) (i j : ℕ) :
    w495789 (w743107 s f) i j = if (i, j) ∈ s then f (i, j) else 0 := by
  have : w495789 (w743107 s f) i j = ∑ b ∈ s, w495789 (monomial b.2 (monomial b.1 (f b))) i j := by
    unfold w495789 w743107
    rw [finsetSum_coeff, finsetSum_coeff]
  rw [this]
  simp only [w261876]
  simp

theorem w455262 {p q i j : ℕ} (hi : i ≤ p) (hj : j ≤ q) (a : L) :
    (monomial j (monomial i a) : L[X][X]) ∈ box p q := by
  refine ⟨w767609.mpr fun k => ?_, (natDegree_monomial_le _).trans hj⟩
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans hi
  · simp

theorem w997754 {p q : ℕ} (f : ℕ × ℕ → L) :
    w743107 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ box p q := by
  have : w743107 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) f ∈ w870571 (L := L) p q := by
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    exact w455262 (Nat.lt_succ_iff.mp hb.1) (Nat.lt_succ_iff.mp hb.2) _
  exact this

theorem w327236 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) :
    G = w743107 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) (fun w842588 => w495789 G w842588.1 w842588.2) := by
  apply w345925
  intro i j
  rw [w180075]
  split_ifs with h
  · rfl
  · simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at h
    apply w274094 hG
    omega

noncomputable def w922827 (p q : ℕ) : w870571 (L := L) p q →ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) where
  toFun G := fun w842588 => w495789 (G : L[X][X]) w842588.1 w842588.2
  map_add' := by
    intro G H
    funext w842588
    simp [w495789]
  map_smul' := by
    intro c G
    funext w842588
    simp [w495789]

theorem w687189 (p q : ℕ) : Function.Bijective (w922827 (L := L) p q) := by
  constructor
  · intro G H h
    apply Subtype.ext
    apply w345925
    intro i j
    by_cases hij : i ≤ p ∧ j ≤ q
    · have := congrFun h (⟨i, Nat.lt_succ_of_le hij.1⟩, ⟨j, Nat.lt_succ_of_le hij.2⟩)
      exact this
    · have h' : p < i ∨ q < j := by omega
      rw [w274094 G.2                h', w274094 H.2 h']
  · intro f
    let F : ℕ × ℕ → L := fun w842588 =>
      if h : w842588.1 < p + 1 ∧ w842588.2 < q + 1 then f (⟨w842588.1, h.1⟩, ⟨w842588.2, h.2⟩) else 0
    refine ⟨⟨w743107 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F, w997754 F⟩, ?_⟩
    funext w842588
    have := w180075 (Finset.range (p + 1) ×ˢ Finset.range (q + 1)) F w842588.1 w842588.2
    simp only [w922827, LinearMap.coe_mk, AddHom.coe_mk]
    rw [this]
    have h1 : (w842588.1 : ℕ) ≤ p := Nat.lt_succ_iff.mp w842588.1.2
    have h2 : (w842588.2 : ℕ) ≤ q := Nat.lt_succ_iff.mp w842588.2.2
    simp [F, h1, h2]

noncomputable def w655348 (p q : ℕ) : w870571 (L := L) p q ≃ₗ[L] (Fin (p + 1) × Fin (q + 1) → L) :=
  LinearEquiv.ofBijective (w922827 p q) (w687189 p q)

instance w828391 (p q : ℕ) :
    FiniteDimensional L (w870571 (L := L) p q) :=
  LinearEquiv.finiteDimensional (w655348 p q).symm

end C

theorem v458626 (p q : ℕ) : Module.finrank L (C.w870571 (L := L) p q) = (p + 1) * (q + 1) := by
  rw [LinearEquiv.finrank_eq (C.w655348 p q), Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

namespace C

theorem w087797 {ι ι' : Type*} (g : ι → L[X]) (g' : ι' → L[X]) {p q : ℕ}
    (hg : Submodule.span L (Set.range g) = Polynomial.degreeLT L (p + 1))
    (hg' : Submodule.span L (Set.range g') = Polynomial.degreeLT L (q + 1)) :
    Submodule.span L (Set.range fun w842588 : ι × ι' => C (g w842588.1) * (g' w842588.2).map C) =
      w870571 p q := by
  let B : L[X] →ₗ[L] L[X] →ₗ[L] L[X][X] := LinearMap.mk₂ L (fun u v => C u * v.map C)
    (by intros; simp [add_mul])
    (by intro c u v; rw [← Polynomial.smul_C, smul_mul_assoc])
    (by intros; rw [Polynomial.map_add, mul_add])
    (by
      intro c u v
      rw [← mul_smul_comm]
      congr 1
      ext n : 1
      simp [coeff_map, coeff_smul, Polynomial.smul_C])
  have hS : Submodule.span L (Set.range fun w842588 : ι × ι' => C (g w842588.1) * (g' w842588.2).map C) =
      Submodule.map₂ B (Submodule.span L (Set.range g)) (Submodule.span L (Set.range g')) := by
    rw [Submodule.map₂_span_span, Set.image2_range]
    rfl
  rw [hS, hg, hg']
  apply le_antisymm
  · rw [Submodule.map₂_le]
    intro u hu v w573381
    have := w580702 (w811202 (w428806 hu))
      (w644383 (w428806 w573381))
    show C u * v.map C ∈ box p q
    simpa using this
  · intro G hG
    rw [w327236 hG]
    apply Submodule.sum_mem
    intro b hb
    simp only [Finset.mem_product, Finset.mem_range] at hb
    have h1 : (monomial b.1 (w495789 G b.1 b.2) : L[X]) ∈ degreeLT L (p + 1) := by
      rw [mem_degreeLT]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast hb.1)
    have h2 : ((X : L[X]) ^ b.2) ∈ degreeLT L (q + 1) := by
      rw [mem_degreeLT]
      exact (degree_X_pow_le _).trans_lt (by exact_mod_cast hb.2)
    have := Submodule.apply_mem_map₂ B h1 h2
    convert this using 1
    simp [B, Polynomial.map_pow, C_mul_X_pow_eq_monomial]

theorem w557719 (x y : L) (G : L[X][X]) :
    (G.map (evalRingHom x)).eval y = G.evalEval x y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, evalEval_add, hp, hq]
  | monomial n a => simp [Polynomial.evalEval, eval_monomial]

theorem w611123 {p q : ℕ} {G : L[X][X]} (hG : G ∈ box p q) (xs w660904 : Finset L)
    (hx : p + 1 ≤ xs.card) (hy : q + 1 ≤ w660904.card)
    (h : ∀ x ∈ xs, ∀ y ∈ w660904, G.evalEval x y = 0) : G = 0 := by
  have hcol : ∀ x ∈ xs, G.map (evalRingHom x) = 0 := by
    intro x hx
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ w660904
    · intro y hy
      rw [w557719]
      exact h x hx y hy
    · exact (natDegree_map_le.trans hG.2).trans_lt (by omega)
  ext j i
  have hj : G.coeff j = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ xs
    · intro x hx
      have := congrArg (fun P : L[X] => P.coeff j) (hcol x hx)
      simpa [coeff_map] using this
    · exact (w767609.mp hG.1 j).trans_lt (by omega)
  simp [hj]

theorem w041573 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) (x : L) :
    w131897.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ w131897 := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have : (w131897.map (evalRingHom x)).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, coe_evalRingHom] at this
    exact dvd_iff_isRoot.mpr this
  obtain ⟨r, hr⟩ := hdvd
  rcases w186381.1.isUnit_or_isUnit hr with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.mp hu)
  · have h1 := w186381.2.2.2.1
    have : w901615 w131897 = 0 := by
      unfold w901615
      rw [hr, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero x)) hu.ne_zero, natDegree_C,
        natDegree_eq_zero_of_isUnit hu]
    omega

theorem w302540 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) (x : L) (w660904 : Finset L)
    (h : ∀ y ∈ w660904, (x, y) ∈ w195482 w131897) : w660904.card ≤ w901615 w131897 := by
  have hP := w041573 w186381 x
  have hsub : w660904.val ⊆ (w131897.map (evalRingHom x)).roots := by
    intro y hy
    rw [mem_roots hP, IsRoot.def, w557719]
    exact h y hy
  exact (card_le_degree_of_subset_roots hsub).trans natDegree_map_le

theorem w785831 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) (y : L) (xs : Finset L)
    (h : ∀ x ∈ xs, (x, y) ∈ w195482 w131897) : xs.card ≤ w166291 w131897 := by
  have := w302540 (w568666.mpr w186381) y xs (fun x hx => by
    rw [w457261]
    exact h x hx)
  rwa [w027406] at this

theorem w511719 {m : ℕ} {w131897 : L[X][X]} (w186381 : w030724 m w131897) (x : L) :
    {y : L | (x, y) ∈ w195482 w131897}.Finite := by
  classical
  apply ((w131897.map (evalRingHom x)).roots.toFinset.finite_toSet).subset
  intro y hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots (w041573 w186381 x), IsRoot.def, w557719]
  exact hy

theorem w608782 {w131897 G : L[X][X]} (w186381 : w131897 ≠ 0) {p q : ℕ} (hG : G ∈ box p q)
    (h : w131897 ∣ G) : ∃ R ∈ box (p - w166291 w131897) (q - w901615 w131897), G = w131897 * R := by
  obtain ⟨R, rfl⟩ := h
  by_cases hR : R = 0
  · subst hR
    exact ⟨0, ⟨by simp [w166291], by simp [w901615]⟩, by simp⟩
  · refine ⟨R, ⟨?_, ?_⟩, rfl⟩
    · have := hG.1
      rw [w713721 w186381 hR] at this
      show w166291 R ≤ p - w166291 w131897
      omega
    · have := hG.2
      rw [w573631 w186381 hR] at this
      show w901615 R ≤ q - w901615 w131897
      omega

end C

end w018216
