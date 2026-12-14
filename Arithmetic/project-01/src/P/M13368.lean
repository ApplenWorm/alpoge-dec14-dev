import P.M57774

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial Matrix w595962

namespace w902133

variable {g M : ℕ}

def w028458 (S : v697191 g M) : Equiv.Perm (w935068 g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def w593190 (σ : Equiv.Perm (w935068 g M)) (π : Equiv.Perm (w246527 g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → w935068 g M × w935068 g M) ×
      (Fin D → Fin n × (Fin g → w246527 g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def w845951 (S : v697191 g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → w246527 g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def w335055 (S : v697191 g M) (q : (Fin g → w246527 g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def w723070 (S : v697191 g M) {n D : ℕ} (q : (Fin n → w935068 g M × w935068 g M) ×
    (Fin D → Fin n × (Fin g → w246527 g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, w335055 S (q.2 i).2

variable {S : v697191 g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (w246527 g M)}

theorem w349920 (h : w789361 S Ω W κ A) (E : Fin g → w935068 g M) :
    (of fun i j => w970752 {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => w970752 {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem w680059 (h : w789361 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → w246527 g M) :
    w536392 M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * w536392 M W (π ∘ E)) ^ 4 := by
  have hW : w536392 M W (π ∘ E) = (of fun i j => w970752 {j} M W 0 (S.map (E i).1)).det := by
    simp only [w536392, w652013, Function.comp_apply, hπ]
  have w976298 : w536392 M Ω E = (of fun i j => w970752 {j} M Ω 0 (E i).1).det := rfl
  rw [hW, w976298, w349920 h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => w970752 {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem w293201 (h : w789361 S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → w246527 g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (w391372 Ω q) =
      C (w845951 S κ A q) * w391372 W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have w841431 : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (v049955 Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (v049955 W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, v049955, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [w391372]
  rw [AlgHom.map_det, w841431, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, w845951, map_mul,
    map_prod]
  ring

theorem w345703 (h : w789361 S Ω W κ A) (q : (Fin g → w246527 g M) × Fin g) :
    w845951 S κ A q ^ 4 = κ ^ (4 * (g + 1)) * w335055 S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [w845951, w335055, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have w376869 : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [w376869]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem w916031 (w745081 : ∀ c : w935068 g M × w935068 g M, IsLinearMap ℂ (v259780 W c)) (h : w789361 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : w935068 g M × w935068 g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → w246527 g M) × Fin g) :
    v259780 Ω c (∏ i ∈ t, w391372 Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, w845951 S κ A (F i)) *
        v259780 W (S.map c.1, S.map c.2) (∏ i ∈ t, w391372 W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [w293201 h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (w745081 _).map_smul, smul_eq_mul]
  ring

theorem w864244 (w745081 : ∀ c : w935068 g M × w935068 g M, IsLinearMap ℂ (v259780 W c)) (h : w789361 S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → w935068 g M × w935068 g M) ×
      (Fin D → Fin n × (Fin g → w246527 g M) × Fin g)) :
    w205698 Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (w723070 S q * w205698 W (w593190 (w028458 S) π n D q)) ^ 4 := by
  have hW : w205698 W (w593190 (w028458 S) π n D q) = ∏ j, v259780 W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, w391372 W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, w205698, Finset.prod_congr rfl fun j _ => w916031 w745081 h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, w845951 S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, w335055 S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => w345703 h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [w723070, mul_pow, mul_pow, hA, hB]
  ring

end w902133

open w902133 in
theorem w775261 : w902133 := by
  intro w769049 w250633 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := w769049 g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ w976298 hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.w033751]
    · obtain ⟨A, hA⟩ := hT Ω W κ w976298 hW hG
      exact ⟨hA.null, fun E => w680059 hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := w769049 g M hM h4 T
    refine ⟨S, w593190 (w028458 S) π n D, w723070 S, fun q => ?_, fun Ω W κ w976298 hW hG => ?_⟩
    · simp [w723070, w335055, mul_pow, ← Finset.prod_pow, S.w033751]
    · obtain ⟨A, hA⟩ := hT Ω W κ w976298 hW hG
      exact ⟨hA.null, fun q => w864244 (fun c => (w250633 g M W c hW).1) hA hπ q⟩

end w439130.w611278.w960669
