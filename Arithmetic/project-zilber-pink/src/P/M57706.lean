import P.M12698
import P.M04123
set_option autoImplicit false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138 NumberField
open w228282.w642562 (w870640 w958879 w851393 w022064 w886607 w775760 w903345 w908730 w997940 w794536 v019152 w941953 ht w654877 w337852 w521768 w703009 w860403 w930260 w704813 v261831 w892880 w693447)
open w228282.w205746 (w816339 w236842 Ext v998734 w524528 w502376 w362267 w707241)
open w228282.w642562.G (w292559 w756336 w983115 w713244 w230034 w249103 w922871 w960584 w396367 v385319 pp w642604)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {R : Type} [CommRing R] {n : Type} {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g}
theorem w038780 (f : Fin g₀ → Fin g) (A : Matrix (w613553 g) n R) : (v133105 R f)ᵀ * A = A.submatrix (Sum.map f f) id := by
  ext a b; simp [v133105, mul_apply, one_apply]
theorem w049358 (f : Fin g₀ → Fin g) (A : Matrix n (w613553 g) R) : A * v133105 R f = A.submatrix id (Sum.map f f) := by
  ext a b; simp [v133105, mul_apply, one_apply]
theorem w344922 (hf : Function.Injective f) : (v133105 R f)ᵀ * v133105 R f = 1 := by
  rw [w038780]; exact submatrix_one _ (hf.sumMap hf)
theorem w945820 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) : v133105 R f * v133105 R h = v133105 R (f ∘ h) := by
  rw [w049358]; ext a (b | b) <;> rfl
theorem w753011 : v133105 R (id : Fin g → Fin g) = 1 := by ext a (b | b) <;> rfl
theorem w418196 (d : ∀ a b, f a ≠ h b) : (v133105 R f)ᵀ * v133105 R h = 0 := by
  rw [w038780]; ext (a | a) (b | b) <;> simp [v133105, one_apply, d]
theorem w241379 (f : Fin g₀ → Fin g) : J (Fin g) R * v133105 R f = v133105 R f * J (Fin g₀) R := by
  have : v133105 R f = fromBlocks ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) 0 0 ((1 : Matrix (Fin g) (Fin g) R).submatrix id f) := by
    ext (a | a) (b | b) <;> simp [v133105, one_apply]
  simp [this, J, fromBlocks_multiply]
theorem w670470 (f : Fin g₀ → Fin g) : (v133105 R f)ᵀ * J (Fin g) R = J (Fin g₀) R * (v133105 R f)ᵀ := by
  have := congrArg transpose (w241379 (R := R) f)
  simpa [J_transpose] using this
theorem w902367 (d : w613553 g → R) (f : Fin g₀ → Fin g) : diagonal d * v133105 R f = v133105 R f * diagonal (d ∘ Sum.map f f) := by
  ext a b
  by_cases e : a = Sum.map f f b <;> simp [v133105, one_apply, e]
theorem w143972 {S : Type} [CommRing S] (φ : R →+* S) (f : Fin g₀ → Fin g) : (v133105 R f).map φ = v133105 S f := by
  ext a b; simp [v133105, one_apply, apply_ite φ]
theorem w982089 (hf : Function.Injective f) {N : ℕ} {B : Matrix (w613553 g₀) n ℤ} (hB : ∀ i j, |B i j| ≤ N) (x j) :
    |(v133105 ℤ f * B) x j| ≤ N := by
  by_cases e : ∃ a, x = Sum.map f f a
  · obtain ⟨a, rfl⟩ := e
    have : (v133105 ℤ f * B).submatrix (Sum.map f f) id = B := by rw [← w038780, ← Matrix.mul_assoc, w344922 hf, Matrix.one_mul]
    exact (congrArg abs (congrFun (congrFun this a) j)).le.trans (hB a j)
  · push Not at e
    simp [v133105, mul_apply, one_apply, e]
theorem w579304 (hf : Function.Injective f) {N : ℕ} {B : v460876 g₀ ℤ} (hB : ∀ i j, |B i j| ≤ N) (x y) : |up f B x y| ≤ N := by
  have := w982089 hf (B := (v133105 ℤ f * B)ᵀ) (fun i j => w982089 hf hB j i) y x
  have e : v133105 ℤ f * (v133105 ℤ f * B)ᵀ = (up f B)ᵀ := by simp [up, Matrix.mul_assoc]
  rwa [e] at this
def w795360 (R : Type) [CommRing R] (f : Fin g₀ → Fin g) : v460876 g₀ R →ₗ[R] v460876 g R where
  toFun := up f
  map_add' A B := by simp only [up, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp only [up, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
theorem w759210 (A B : v460876 g₀ R) : up f (A + B) = up f A + up f B := (w795360 R f).map_add A B
theorem w548546 (A B : v460876 g₀ R) : up f (A - B) = up f A - up f B := (w795360 R f).map_sub A B
theorem w642625 (c : R) (A : v460876 g₀ R) : up f (c • A) = c • up f A := (w795360 R f).map_smul c A
theorem w972818 : up f (0 : v460876 g₀ R) = 0 := (w795360 R f).map_zero
theorem w347699 (hf : Function.Injective f) (A B : v460876 g₀ R) : up f A * up f B = up f (A * B) := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (v133105 R f)ᵀ, w344922 hf, Matrix.one_mul]
theorem w231455 (d : ∀ a b, f a ≠ h b) (A : v460876 g₀ R) (B : v460876 g₁ R) : up f A * up h B = 0 := by
  simp only [up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (v133105 R f)ᵀ, w418196 d, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero]
theorem w065356 (A : v460876 g₀ R) : (up f A)ᵀ = up f Aᵀ := by simp [up, Matrix.mul_assoc]
theorem w204390 (f : Fin g₀ → Fin g) (h : Fin g₁ → Fin g₀) (A : v460876 g₁ R) : up f (up h A) = up (f ∘ h) A := by
  simp only [up, ← w945820, transpose_mul, Matrix.mul_assoc]
theorem w785275 (A : v460876 g R) : up id A = A := by simp [up, w753011]
theorem w884026 {X : v460876 g R} {Y : v460876 g₀ R} (e : X * v133105 R f = v133105 R f * Y) (A : v460876 g₀ R) : X * up f A = up f (Y * A) := by
  simp only [up, ← Matrix.mul_assoc, e]
theorem w559721 {X : v460876 g R} {Y : v460876 g₀ R} (e : (v133105 R f)ᵀ * X = Y * (v133105 R f)ᵀ) (A : v460876 g₀ R) :
    up f A * X = up f (A * Y) := by simp only [up, Matrix.mul_assoc, e]
theorem w383175 {S : Type} [CommRing S] (φ : R →+* S) (A : v460876 g₀ R) : (up f A).map φ = up f (A.map φ) := by
  rw [up, Matrix.map_mul, Matrix.map_mul, transpose_map, w143972]; rfl
theorem w922456 (hf : Function.Injective f) (A : v460876 g₀ R) : (v133105 R f)ᵀ * up f A * v133105 R f = A := by
  simp only [up, Matrix.mul_assoc, w344922 hf, Matrix.mul_one]
  rw [← Matrix.mul_assoc, w344922 hf, Matrix.one_mul]
theorem w143355 (hf : Function.Injective f) {A B : v460876 g₀ R} (e : up f A = up f B) : A = B := by
  rw [← w922456 hf A, e, w922456 hf]
theorem w336246 {A : v460876 g₀ R} (h : w238469 A) : w238469 (up f A) := by
  rw [w238469, w065356, w559721 (w670470 f), w884026 (w241379 f), ← w759210, h, w972818]
theorem w210809 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (X : Matrix (w613553 g₀ ⊕ w613553 g₁) (w613553 g₀ ⊕ w613553 g₁) R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) X =
      fromCols (v133105 R (e ∘ .inl)) (v133105 R (e ∘ .inr)) * X * (fromCols (v133105 R (e ∘ .inl)) (v133105 R (e ∘ .inr)))ᵀ := by
  have : fromCols (v133105 R (e ∘ .inl)) (v133105 R (e ∘ .inr)) =
      (1 : v460876 g R).submatrix id ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) := by
    ext a ((b | b) | (b | b)) <;> rfl
  rw [this]
  generalize (Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e) = E
  ext x y
  obtain ⟨x, rfl⟩ := E.surjective x
  obtain ⟨y, rfl⟩ := E.surjective y
  simp [-Fintype.sum_sum_type, mul_apply, one_apply]
theorem w950612 (e : Fin g₀ ⊕ Fin g₁ ≃ Fin g) (A : v460876 g₀ R) (B : v460876 g₁ R) :
    reindex ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e)) ((Equiv.sumSumSumComm _ _ _ _).trans (e.sumCongr e))
      (fromBlocks A 0 0 B) = up (e ∘ .inl) A + up (e ∘ .inr) B := by
  simp [w210809, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows, up, -reindex_apply]
theorem w335025 (a b : ℕ) : up (Fin.castAdd b) (1 : v460876 a R) + up (Fin.natAdd a) (1 : v460876 b R) = 1 :=
  (w950612 finSumFinEquiv 1 1).symm.trans (by rw [fromBlocks_one]; exact submatrix_one_equiv _)
theorem w266914 (A B : v460876 (g + r) R) : w496204 A B = up (w642562.w899098 false) A + up (w642562.w899098 true) B := w950612 _ A B
theorem w517888 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.castAdd r = Fin.castAdd r ∘ f := funext fun i => by simp [ih]
theorem w432836 (f : Fin g₀ → Fin g) : ih r f ∘ Fin.natAdd g₀ = Fin.natAdd g := funext fun i => by simp [ih]
theorem w273046 : ih r (id : Fin g → Fin g) = id := funext fun i => by induction i using Fin.addCases <;> simp [ih]
theorem w510709 (hf : Function.Injective f) : Function.Injective (ih r f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ih, Fin.ext_iff] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact e
theorem w815024 (b : Bool) : Function.Injective (w642562.w899098 (g := g) (r := r) b) := fun x y e => by
  cases b <;> simpa [w642562.w899098] using e
theorem w316459 (x y : Fin (g + r)) : w642562.w899098 false x ≠ w642562.w899098 true y := by simp [w642562.w899098]

def w141995 {r₁ : ℕ} (h : Fin (g₁ + r₁) → Fin (g + r)) : Prop :=
  Function.Injective h ∧ ∀ (R : Type) [CommRing R] x, w396367 g r R (h x) = w396367 g₁ r₁ R x
theorem w689079 (hf : Function.Injective f) : w141995 (ih r f) :=
  ⟨w510709 hf, fun R _ x => by induction x using Fin.addCases <;> simp [ih, w396367]⟩
theorem w082773 (b : Bool) : w141995 (g := g + g) (r := r + r) (w642562.w899098 (g := g) (r := r) b) :=
  ⟨w815024 b, fun R _ x => by cases b <;> induction x using Fin.addCases <;> simp [w642562.w899098, w573246, w396367]⟩
section
variable {r₁ : ℕ} {h : Fin (g₁ + r₁) → Fin (g + r)} (H : w141995 h) (A : v460876 (g₁ + r₁) R)
include H
theorem w934354 : v385319 g r R * v133105 R h = v133105 R h * v385319 g₁ r₁ R := by
  rw [v385319, w902367, v385319]; congr 2; ext (a | a) <;> simp [H.2]
theorem w192356 : pp g r R * v133105 R h = v133105 R h * pp g₁ r₁ R := by
  rw [pp, w902367, pp]; congr 2; ext (a | a) <;> simp [H.2]
theorem w969948 : v385319 g r R * up h A = up h (v385319 g₁ r₁ R * A) := w884026 (w934354 H) A
theorem w967097 : pp g r R * up h A = up h (pp g₁ r₁ R * A) := w884026 (w192356 H) A
theorem w554895 : up h A * v385319 g r R = up h (A * v385319 g₁ r₁ R) := w559721 (by
  simpa [w642562.G.w590894] using congrArg transpose (w934354 (R := R) H)) A
theorem w504750 : up h A * pp g r R = up h (A * pp g₁ r₁ R) := w559721 (by
  simpa [w642562.G.w043010] using congrArg transpose (w192356 (R := R) H)) A
end
theorem w080527 : v385319 g r R + pp g r R = up (Fin.natAdd g) 1 := by
  rw [v385319, pp, diagonal_add, ← Matrix.mul_one (diagonal _), ← w335025 g r, mul_add, w884026 (w902367 _ _),
    w884026 (w902367 _ _), mul_one, mul_one]
  convert zero_add _
  · rw [← w972818 (f := Fin.castAdd r), ← diagonal_zero]; congr 2; ext (a | a) <;> simp [w396367]
  · rw [← diagonal_one]; congr 1; ext (a | a) <;> simp [w396367]
theorem v288430 (f : Fin g₀ → Fin g) : up (ih r f) (1 : v460876 (g₀ + r) R) = up (Fin.castAdd r ∘ f) 1 + (v385319 g r R + pp g r R) := by
  rw [← w335025 g₀ r, w759210, w204390, w204390, w517888, w432836, w080527]
theorem w437514 (hf : Function.Injective f) : up (ih r f) (v385319 g₀ r R) = v385319 g r R := by
  have a : up (ih r f) (v385319 g₀ r R + pp g₀ r R) = v385319 g r R + pp g r R := by rw [w080527, w080527, w204390, w432836]
  have := congrArg (· * v385319 g r R) a
  simpa only [w554895 (w689079 hf), add_mul, w642562.G.w369079, w642562.G.w349640, add_zero] using this
theorem w301186 (hf : Function.Injective f) {c : R} {A : v460876 (g₀ + r) R} (h : w642604 c A) : w642604 c (up (ih r f) A) :=
  ⟨w336246 h.1, by rw [w554895 (w689079 hf), h.2, w642625, w437514 hf]⟩
end

section
variable {R : Type} [Field R] (c c' : R) (a a' : v460876 g R) (v v' : w228282.w772616 g r R) (S S' : w599178 r R)
theorem w865639 (f : Fin g₀ → Fin g) (c : R) (a : v460876 g₀ R) (v : w228282.w772616 g₀ r R) (S : w599178 r R) :
    up (ih r f) (v602622 c a v S) = v602622 c (up f a) (v133105 R f * v) S := by
  have w : ∀ (G : ℕ) (X : Matrix (w613553 G ⊕ w613553 r) (w613553 G ⊕ w613553 r) R), reindex (w694113 G r) (w694113 G r) X =
      fromCols (v133105 R (Fin.castAdd r)) (v133105 R (Fin.natAdd G)) * X *
        (fromCols (v133105 R (Fin.castAdd r)) (v133105 R (Fin.natAdd G)))ᵀ := fun G X => w210809 finSumFinEquiv X
  have e : v133105 R (ih r f) * fromCols (v133105 R (Fin.castAdd r)) (v133105 R (Fin.natAdd g₀)) =
      fromCols (v133105 R (Fin.castAdd r)) (v133105 R (Fin.natAdd g)) * fromBlocks (v133105 R f) 0 0 (1 : v460876 r R) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, w945820, w945820, w945820, w517888, w432836]
    simp
  rw [v602622, v602622, w683382, w683382, w, w, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (v133105 R _)ᵀ,
    ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  simp [fromBlocks_transpose, fromBlocks_multiply, mul_fromCols, fromRows_mul, Matrix.mul_assoc, w670470, up]
theorem w001122 (v' : Matrix (Fin r) (w613553 g) R) (c d : w599178 r R) (x y) :
    w683382 a v v' S c d (w694113 g r x) (w694113 g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem w728194 {K : Type} [Field K] (l : R →+ K) : (v602622 c a v S).map l = v602622 (l c) (a.map l) (v.map l) (S.map l) := by
  ext x y
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
  simp only [v602622, map_apply, w001122]
  rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, apply_ite l, J, mul_apply]
theorem w138100 : v602622 (1 : R) 0 (0 : w228282.w772616 g r R) 0 = pp g r R - v385319 g r R := by
  ext x y
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective x
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective y
  simp only [v602622, w001122, pp, v385319, Matrix.sub_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [one_apply, w694113, w396367, neg_ite]
def w176804 (R : Type) [Field R] : w228282.w772616 g r R →ₗ[R] w228282.w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [w601501, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [w601501, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem w968964 : w601501 v v' = w176804 R v v' := rfl
theorem w063415 : w176804 R v v' = -w176804 R v' v := (neg_sub _ _).symm
theorem w419177 : w176804 R v v = 0 := sub_self _
variable (m1 : w819929)
include m1
theorem w108492 : v602622 c a v S = v602622 c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem w659188 : v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem w979114 : v602622 c a v S - v602622 c' a' v' S' = v602622 (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem w315849 : v602622 (0 : R) 0 (0 : w228282.w772616 g r R) 0 = 0 := by
  simpa only [sub_self] using (w979114 (0 : R) 0 0 0 (0 : w228282.w772616 g r R) 0 0 0 m1).symm
theorem w651891 : c' • v602622 c a v S = v602622 (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, w315849 m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem w020874 (h : w238469 a) (h' : S.IsSymm) : w642604 (-c) (v602622 c a v S) :=
  (((m1 g r).2.1 R _ c).2 ⟨a, v, S, h, h', rfl⟩).imp_right w642562.G.w329511.1
end
end w228282.w580425
