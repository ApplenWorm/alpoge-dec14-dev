import P.M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace w675311
namespace w456837

section w900565
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem w032885 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
    (P * Q).det = ∑ f : Fin c → m, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  have e : ∀ i, (P * Q) i = ∑ k, P i k • Q k := fun i => by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have s := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => P i k • Q k)
  have t : ∀ f : Fin c → m, (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap
      (fun i => P i (f i) • Q (f i)) = (∏ i, P i (f i)) * (Q.submatrix f id).det := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  show Matrix.detRowAlternating (fun i => (P * Q) i) = _
  simp_rw [e]
  exact s.trans (Finset.sum_congr rfl fun f _ => t f)

theorem w078815 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [w032885] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem w116920 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := w078815 _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end w900565

section w141201
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def w874362 {J : Type} (G : J → v288669 N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem w830726 {J : Type} (G : J → v288669 N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (v015178 G ι κ) = ((w874362 φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem v957874 {J T : Type} [Fintype T] (F : J → v288669 N A) (H : T → v288669 N A) (M : J → T → v288669 N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem v716576 {J : Type} [Fintype J] {G : J → v288669 N A} {f : v288669 N A} (hf : f ∈ gen G) :
    ∃ M : J → v288669 N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (v288669 N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem w758858 {T : Type} [Fintype T] (G : T → v288669 N A) (M : T → v288669 N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem w121878 {J : Type} [Fintype J] {G : J → v288669 N A} {I : Ideal (v288669 N A)} {h : v288669 N A} (hh : ∀ j, h * G j ∈ I)
    {f : v288669 N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := v716576 hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → v288669 N A} {G' : J' → v288669 N A} (e : gen G = gen G')
    (o : w662836 (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (v015178 G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (v015178 G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => v716576 (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (w874362 φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (w874362 φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, w874362, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact v957874 φ x (G ∘ ι) G' M hM v t (κ i)
  rw [w830726, q] at h
  obtain ⟨f, hf⟩ := w078815 _ _ h
  exact ⟨f, by rwa [w830726]⟩

end w141201

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem v322997 {J J' : Type} [Fintype J'] {G : J → v288669 N A} {G' : J' → v288669 N A} (e : gen G = gen G') {c : ℕ}
    (hr : v589840 c G) : v589840 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem w898036 {J J' : Type} [Fintype J] [Fintype J'] {G : J → v288669 N A} {G' : J' → v288669 N A} (e : gen G = gen G')
    {c : ℕ} (hs : w802996 c G) : w802996 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have w522673 : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have w560251 : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => w121878 hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => v716576 (hG' j)
  let w056814 : Matrix (Fin c) (Fin c) (v288669 N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, w056814.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : w056814 *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, w056814, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : w056814.adjugate *ᵥ (w056814 *ᵥ fun u => G (ι u)) = w056814.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := w758858 (G' ∘ ι') (fun s => w056814.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, w056814.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x w056814.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det w056814
    have q : eval₂ φ x h • (w874362 φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (w874362 φ x G).submatrix ι κ := by
      ext s i
      have l := v957874 φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => w522673 (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, w560251, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, w874362, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [w830726] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [w830726]

end One

section w618230
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem w606434 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (w341306.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [w341306.subst]
  · intro p q hp hq
    simp only [w341306.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [w341306.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem w078240 (w582664 : w341306.w711768) (h : v288669 N A) (g : GL (Fin N) A) :
    eval₂ φ x (w341306.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((w582664 N A h).2.2.2.2.2.1 k φ).1 g.val, w606434, eval_map]

theorem v113546 (w582664 : w341306.w711768) (G : v288669 N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (w341306.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((w582664 N A G).2.2.2.2.2.1 k φ).1 g.val,
    (w582664 N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem w422380 (mv : w582685) {J : Type} (G : J → v288669 N A) (g : GL (Fin N) A) :
    gen (fun j => w341306.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem w050458 (mv : w582685) {J : Type} (G : J → v288669 N A) (g : GL (Fin N) A) :
    w662836 (gen fun j => w341306.subst g.val (G j)) φ x ↔ w662836 (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [w422380 mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem w417545 (w582664 : w341306.w711768) {J : Type} {G : J → v288669 N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (v015178 G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (v015178 (fun j => w341306.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (w874362 φ x fun j => w341306.subst g.val (G j)).submatrix ι id =
      (w874362 φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, w874362, Matrix.of_apply, Matrix.mul_apply, id_eq, v113546 φ x w582664]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (w874362 φ x fun j => w341306.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (w874362 φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [w830726, ← r] at hx
  obtain ⟨f, hf⟩ := w116920 _ _ hx
  exact ⟨f, by rwa [w830726]⟩

theorem w716268 (w582664 : w341306.w711768) (mv : w582685) {J : Type} {G : J → v288669 N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : v589840 c G) : v589840 c fun j => w341306.subst g.val (G j) := by
  intro k _ φ x o
  rw [w050458 φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := w417545 φ x w582664 g hx
  exact ⟨ι, f, hf⟩

theorem w072127 (w582664 : w341306.w711768) (mv : w582685) {J : Type} {G : J → v288669 N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : w802996 c G) : w802996 c fun j => w341306.subst g.val (G j) := by
  intro k _ φ x o
  rw [w050458 φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := w417545 φ x w582664 g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, w341306.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => w341306.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : v288669 N A →ₐ[A] v288669 N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : v288669 N A →ₐ[A] v288669 N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, w078240 φ x w582664]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end w618230

end w456837

open w456837 in
theorem w501048 : w341306.w711768 → w274341 → w582685 → w994444 := by
  intro w582664 _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => w341306.subst g.val (G j)) = gen G' := (w422380 mv G g).trans e.symm
  exact ⟨fun hr => v322997 e' (w716268 w582664 mv g hr), fun hs => w898036 e' (w072127 w582664 mv g hs)⟩

end w675311
