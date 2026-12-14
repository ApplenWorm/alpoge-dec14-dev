import P.M43144
import P.M54242
import P.M62042
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w810138.w954241
open w810138.w468798 (w949109)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def v381367 {R : Type} [Zero R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) : Matrix (Fin (m + m)) (Fin (n + n)) R :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
section
variable {R R' : Type} [CommRing R] [CommRing R'] {m n k : ℕ}
theorem w921607 (A B : Matrix (Fin m) (Fin n) R) (C D : Matrix (Fin n) (Fin k) R) : v381367 A B * v381367 C D = v381367 (A * C) (B * D) := by
  simp [v381367, fromBlocks_multiply]
theorem w901574 : v381367 (1 : Matrix (Fin m) (Fin m) R) 1 = 1 := by simp [v381367]
theorem w766440 (A B : Matrix (Fin m) (Fin n) R) (f : R → R') (h : f 0 = 0) : (v381367 A B).map f = v381367 (A.map f) (B.map f) := by
  rw [v381367, v381367, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h]
theorem w404327 (A B : Matrix (Fin m) (Fin n) R) : (v381367 A B)ᵀ = v381367 Aᵀ Bᵀ := by simp [v381367, fromBlocks_transpose]
theorem w832869 (A B C D : Matrix (Fin m) (Fin n) R) : v381367 A B + v381367 C D = v381367 (A + C) (B + D) := by
  ext a b
  simp only [v381367, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem w089243 (c : R) (A B : Matrix (Fin m) (Fin n) R) : c • v381367 A B = v381367 (c • A) (c • B) := by
  ext a b
  simp only [v381367, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b <;> simp
theorem w154933 (A B : Matrix (Fin m) (Fin n) R) : -v381367 A B = v381367 (-A) (-B) := by
  simpa using w089243 (-1) A B
theorem w919599 {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (v381367 A B)⁻¹ = v381367 A⁻¹ B⁻¹ :=
  inv_eq_right_inv (by rw [w921607, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit),
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB.isUnit), w901574])
end
theorem w067833 (j : Bool) (i : Fin g) : w899098 j (Fin.castAdd r i) = Fin.castAdd (r + r) (v602423 j i) := by
  cases j <;> simp [w899098, w573246, v602423]
theorem w132926 (j : Bool) (i : Fin r) : w899098 j (Fin.natAdd g i) = Fin.natAdd (g + g) (v602423 j i) := by
  cases j <;> simp [w899098, w573246, v602423]
theorem w815024 (j : Bool) : Function.Injective (w899098 (g := g) (r := r) j) := fun a b h => by
  cases j <;> simpa [w899098] using h
theorem w304219 (A B : w300491 (g + r)) (i j : Bool) (a b : Fin (g + r)) :
    w228578 A B (w899098 i a) (w899098 j b) = if i = j then cond j B A a b else 0 := by
  cases i <;> cases j <;> simp [w228578, w899098]
theorem w891200 {R : Type} [Zero R] {m n : ℕ} {M : Matrix (Fin (m + m)) (Fin (n + n)) R} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ i j a b, M (v602423 i a) (v602423 j b) = if i = j then cond j B A a b else 0) : M = v381367 A B := by
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [v381367, submatrix_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b
  exacts [h false false a b, h false true a b, h true false a b, h true true a b]
theorem w149901 (A B : w300491 (g + r)) : v918804 (w228578 A B) = v381367 (v918804 A) (v918804 B) := w891200 fun i j a b => by
  rw [v918804, submatrix_apply, ← w067833, ← w067833, w304219]; cases j <;> rfl
theorem w783054 {A B : w300491 (g + r)} (hA : A ∈ w982834 g r) (hB : B ∈ w982834 g r) : w833695 (w228578 A B) = v381367 (w833695 A) (w833695 B) := by
  have e1 : w476996 (w228578 A B) = v381367 (w476996 A) (w476996 B) := w891200 fun i j a b => by
    rw [w476996, submatrix_apply, ← w067833, ← w132926, w304219]; cases j <;> rfl
  have e2 : (w228578 A B).submatrix (Fin.natAdd (g + g)) (Fin.natAdd (g + g)) =
      v381367 (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) (B.submatrix (Fin.natAdd g) (Fin.natAdd g)) := w891200 fun i j a b => by
    rw [submatrix_apply, ← w132926, ← w132926, w304219]; cases j <;> rfl
  have w694113 : v708981 (w340883 (w228578 A B)).toRows₂ = v381367 (v708981 (w340883 A).toRows₂) (v708981 (w340883 B).toRows₂) := by
    simp only [w340883, toRows₂_fromRows]
    rw [w149901, e1, w766440 _ _ im rfl, w766440 _ _ im rfl, w919599 (A := (v918804 A).map im) (B := (v918804 B).map im) hA.2.2 hB.2.2,
      w921607, w154933, v708981, w766440 _ _ ofReal rfl]
    rfl
  rw [w833695, e1, e2, w694113, w404327, w404327, w921607, w921607, w832869, w089243, w832869]
  rfl
theorem w569490 (lam : ℝ) (T : w300491 ((g + g) + (r + r))) (j : Bool) :
    (up lam T).submatrix (w899098 j) (w899098 j) = up lam (T.submatrix (w899098 j) (w899098 j)) :=
  w839497 (fun i b => by simp [up, w067833]) (fun i b => by simp [up, w067833]) fun a b => by
    simp [up, w132926, Matrix.one_apply, w613597]
theorem w682748 {R : Type} [Zero R] (A B : v460876 (g + r) R) (i j : Bool) (p q : w613553 (g + r)) :
    w496204 A B (Sum.map (w899098 i) (w899098 i) p) (Sum.map (w899098 j) (w899098 j) q) = if i = j then cond j B A p q else 0 := by
  cases i <;> cases j <;> rcases p with p | p <;> rcases q with q | q <;> simp [w496204, w899098]
theorem w264034 (A : Bool → v460876 (g + r) ℤ) : w769232 (w496204 (A false) (A true)) = w322391 fun j => w769232 (A j) :=
  w069988 fun i j p q => by
    have e : ∀ (j : Bool) (p : w768082 g), Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (v463679 j p) =
        Sum.map (w899098 j) (w899098 j) (Sum.map (Fin.castAdd r) (Fin.castAdd r) p) := by
      rintro j (p | p) <;> simp [w067833]
    rw [w255899, w769232, submatrix_apply, e, e, w682748]; cases j <;> rfl
theorem w585509 {B : ℝ} (h0 : 0 ≤ B) {A A' : v460876 (g + r) ℂ} (h : w488775 B A) (h' : w488775 B A') : w488775 B (w496204 A A') := by
  have : w488775 B (fromBlocks A 0 0 A') := by
    rintro (p | p) (q | q)
    exacts [h p q, norm_zero.trans_le h0, norm_zero.trans_le h0, h' p q]
  exact fun _ _ => this _ _
theorem w545883 {G G' N : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {A : v460876 G ℤ} (h : w217070 N A 1) :
    w217070 N (A.submatrix (Sum.map ι ι) (Sum.map ι ι)) 1 := fun p q => by
  simpa [Matrix.one_apply, (Sum.map_injective.2 ⟨hι, hι⟩).eq_iff] using h (Sum.map ι ι p) (Sum.map ι ι q)

def w086876 {G G' : ℕ} (ι : Fin G' → Fin G) (w : w541248 G) : w541248 G' := w074208 ((sym w).submatrix ι ι)
theorem w143684 {G : ℕ} (w : w541248 G) : (sym w).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2; rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem w065360 {G G' : ℕ} (ι : Fin G' → Fin G) (w : w541248 G) : sym (w086876 ι w) = (sym w).submatrix ι ι :=
  w809892 ((w143684 w).submatrix ι)
theorem w896008 {G G' : ℕ} (ι : Fin G' → Fin G) (w : w541248 G) : AnalyticAt ℂ (w086876 ι) w := by
  refine AnalyticAt.pi fun a => ?_
  simp only [w086876, w074208, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w468798.w612121 G => ℂ) _).analyticAt w
theorem w014087 {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) : Set.MapsTo (w086876 ι) (w624951 G) (w624951 G') :=
  fun w hw => by show sym _ ∈ w499241 G'; rw [w065360]; exact w906444 hι hw
theorem w090512 {G : ℕ} : Continuous (sym : w541248 G → w300491 G) := (w574846 G).continuous_of_finiteDimensional
def w166090 (lam : ℝ) (w : w541248 (g + r)) : w541248 (g + r) := w + w074208 (v394629 g (((lam : ℂ) * I) • (1 : w300491 r)))
theorem w408622 (lam : ℝ) (w : w541248 (g + r)) : sym (w166090 lam w) = up lam (sym w) :=
  ((w574846 _).map_add _ _).trans (congrArg (sym w + ·) (w809892 (w618685 (w408640 _))))

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)} {Γ : Subgroup (w467740 G)}
theorem w792801 (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w437290 : w468798.w522359) (ht : w330708) (w824431 : w468798.w961996) (mon : w468798.w776300) (w350338 : w468798.w455217) (w924829 : w311857)
    (hc : w925139 h S Γ) (cn : IsConnected S) (X : w949109 S Γ g) (w816711 : ∀ γ : Γ, w217070 4 (X.π γ).1 1) :
    w889322 (fun _ => X.π) ((fun p _ => sym (X.pr p.2.1)) '' S) := by
  refine ⟨?_, ?_, cn.2.image _ (continuousOn_pi.2 fun _ => w090512.comp_continuousOn fun p a =>
    (ContinuousAt.comp (f := fun p : w052118 G d e => p.2.1) (X.w464246 p a).1.continuousAt (by fun_prop)).continuousWithinAt),
    fun _ => w816711, fun _ _ Λ hΛ => ?_, fun _ => ?_⟩
  · rintro _ ⟨p, a, rfl⟩ _; exact (X.w464246 p a).2
  · rintro γ _ ⟨p, a, rfl⟩
    exact ⟨_, hc.w050415 γ γ.2 p a, funext fun _ => (congrArg sym (X.w163620 γ p a)).trans (w328986 w367541 _ (X.w464246 p a).2).symm⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact w589345 w437290 ht w824431 hc cn X Λ hΛ p hp q hq
  · obtain ⟨Z, w617143, w020316⟩ := w176967 w030712 mon w350338 w924829 hc cn X
    refine ⟨Z, w617143, ?_⟩
    rintro U hU _ ⟨p, hp, rfl⟩ x hx
    obtain ⟨s, c, u, v⟩ := w020316 p hp
    refine (v x).symm.subst (motive := (· ∈ U)) (sum_mem fun γ a => Submodule.smul_mem _ _ ?_)
    obtain ⟨δ, rfl⟩ := u γ a
    exact hU δ x hx
end

theorem w412692 {Γ : Subgroup (w467740 (g + r))} {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ)
    (γ : Fin n → w467740 (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, w155687 Y → A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y))
    {D : v460876 (g + r) ℂ} (hD : D ∈ w228282.v015092 𝔩) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y, w155687 Y →
      D * w228282.toC Y - w228282.toC Y * D = ∑ i, c i • w228282.toC (v886128 (γ i).1.1 * Y * v886128 (γ i)⁻¹.1.1 - Y) := by
  let Ψ : v460876 (g + r) ℂ →ₗ[ℂ] {Y : v460876 (g + r) ℚ // w155687 Y} → v460876 (g + r) ℂ :=
    .pi fun Y => LinearMap.mulRight ℂ (w228282.toC Y.1) - LinearMap.mulLeft ℂ (w228282.toC Y.1)
  let φ : Γ → {Y : v460876 (g + r) ℚ // w155687 Y} → v460876 (g + r) ℂ := fun γ Y => w228282.toC (v886128 γ.1.1 * Y.1 * v886128 γ⁻¹.1.1 - Y.1)
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 (w590988 (p := .span ℂ (Set.range φ)) Ψ hD (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨n, c, γ, u, v⟩ := h A hA
    have : Ψ (w228282.toC A) = ∑ i, (c i : ℂ) • φ ⟨γ i, u i⟩ := funext fun Y => by
      have := congrArg (Rat.castHom ℂ).mapMatrix (v Y.1 Y.2)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      refine this.trans ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      exact Rat.cast_mul _ _
    rw [this]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  choose γ hγ using fun i => (y i).2
  refine ⟨n, c, γ, fun Y hY => (congrFun e ⟨Y, hY⟩).symm.trans ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← hγ i]; rfl

theorem w222432 (w079641 : v972529) (w180622 : w231960) (G : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ w499241 G, ∀ τ' ∈ w499241 G, ∀ (α α' κ : w467740 G) (B K : ℝ),
    1 ≤ K → w488775 B (w040329 (v089970 α.1 τ)) → w488775 B (w040329 (v089970 α'.1 τ')) → Eqv K τ' (v089970 κ.1 τ) → w488775 (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, hC, E⟩ := w180622 G
  have am : ∀ (γ : w467740 G), ∀ τ ∈ w499241 G, v089970 γ.1 τ ∈ w499241 G := fun γ τ h => by
    rw [(w079641 G).1]; exact (((w079641 G).2.2.2 _ ((w079641 G).2.1 γ).1).2 τ h).1
  refine ⟨C, hC, fun τ h τ' h' α α' κ B K hK w747348 w583709 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (w154094 ℝ (α' * κ * α⁻¹)) (by linarith) w747348 w583709 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (w154094 ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec] at a1
  rw [w731977, w731977, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : v156560 τ' _ ≤ K * v156560 (v089970 κ.1 τ) _ := (e (w154094 ℝ κ *ᵥ w154094 ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (w379476 τ h _))

end w228282.w642562
