import P.M43545
set_option autoImplicit false

noncomputable section
namespace w675311.D.w979360
open MvPolynomial Matrix w341306 w675311.B
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] {N q c d s : ℕ}

theorem w738747 [CharZero K] (O : ValuationSubring K) (t : (2 : K)⁻¹ ∈ O) {g : Matrix (Fin N) (Fin N) ℚ}
    (h : ∃ g', g * g' = 1 ∧ ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}) : ∃ u : GL (Fin N) O, ∀ i j, (u.val i j : K) = g i j := by
  obtain ⟨g', e, h⟩ := h
  have m : ∀ x ∈ Subring.closure {(2 : ℚ)⁻¹}, (x : K) ∈ O := (Subring.closure_le (t := O.toSubring.comap (Rat.castHom K))).2 (by
    rintro _ rfl
    simpa using t)
  have k : (Matrix.of fun i j => (⟨g i j, m _ (h i j).1⟩ : O)) * (Matrix.of fun i j => (⟨g' i j, m _ (h i j).2⟩ : O)) = 1 := Matrix.map_injective O.subtype_injective
    (((map_mul O.subtype.mapMatrix _ _).trans ((map_mul (Rat.castHom K).mapMatrix g g').symm.trans (by rw [e, map_one]))).trans (map_one O.subtype.mapMatrix).symm)
  exact ⟨⟨_, _, k, mul_eq_one_comm.1 k⟩, fun _ _ => rfl⟩
theorem w902116 (v : GL (Fin q) A) (H : Fin q → v288669 N A) : gen (fun j => ∑ j', C (v.val j j') * H j') = gen H := by
  have l : ∀ (M : Matrix (Fin q) (Fin q) (v288669 N A)) H, gen (M *ᵥ H) ≤ gen H := fun M H => Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (gen H).sum_mem (t := Finset.univ) fun i _ => (gen H).mul_mem_left (M j i) (Ideal.subset_span (s := Set.range H) ⟨i, rfl⟩))
  refine (l (v.val.map C) H).antisymm (le_of_eq_of_le ?_ (l ((v⁻¹).val.map C) (v.val.map C *ᵥ H)))
  rw [mulVec_mulVec, ← Matrix.map_mul, v.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
theorem v481252 (w582664 : w711768) (f : A →+* B) (g : Matrix (Fin N) (Fin N) A) (v : Fin q → A) (G : Fin q → v288669 N A) :
    map f (∑ j, C (v j) * subst g (G j)) = ∑ j, C (f (v j)) * subst (g.map f) (map f (G j)) := by
  simp only [map_sum, map_mul, map_C, ((w582664 N A _).2.2.2.2.2.1 B f).1]
theorem v182749 (f : A →+* B) (x : w276638 N d → A) : map f (w596710 x) = w596710 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
theorem v325187 (x : w276638 N d → A) (β : Fin N →₀ ℕ) : (w596710 x).coeff β = if h : β ∈ w276638 N d then x ⟨β, h⟩ else 0 := by
  rw [w596710, coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨β, h⟩ : w276638 N d) (fun α _ n => by rw [coeff_monomial, if_neg fun e => n (Subtype.ext e)]) (by simp), coeff_monomial, if_pos rfl]
  · exact Finset.sum_eq_zero fun α _ => by rw [coeff_monomial, if_neg fun e : α.1 = β => h (e ▸ α.2)]
theorem v201174 {β : Fin N →₀ ℕ} : β ∈ w276638 N d ↔ β.degree = d := by simp [w276638, Finsupp.degree_eq_sum]
theorem hom (x : w276638 N d → A) : (w596710 x).IsHomogeneous d := .sum _ _ _ fun α _ => isHomogeneous_monomial _ (v201174.1 α.2)
theorem w357546 {F : v288669 N A} (h : F.IsHomogeneous d) : w596710 (fun α : w276638 N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun β => by
  rw [v325187]
  split_ifs with k
  exacts [rfl, (h.coeff_eq_zero (mt v201174.2 k)).symm]

def w173687 (z : (Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × w276638 N d → A) (j : Fin q) : v288669 N A :=
  ∑ j', C (z (.inl (.inr (j, j')))) * subst (Matrix.of fun k k' => z (.inl (.inl (k, k')))) (w596710 fun α => z (.inr (j', α)))
attribute [local irreducible] w276638 w596710 subst in
theorem w167406 (w582664 : w711768) (w942729 : w994444) (w841755 : w582685) (w779527 : w451000) (N c d q : ℕ) (U : Fin q → v288669 N (MvPolynomial (Fin q × w276638 N d) ℚ)) (hU : ∀ j, U j = w596710 fun α => X (j, α)) :
    ∃ (t : ℕ) (ψ : Fin t → MvPolynomial (Fin q × w276638 N d) ℚ) (a : Fin q × w276638 N d → MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × w276638 N d) ℚ) (e : Fin N × Fin N ⊕ Fin q × Fin q → ℚ),
      ∀ (K : Type) [Field K] [CharZero K], (∀ G : Fin q → v288669 N K, (∀ j, (G j).IsHomogeneous d) → ∃ y, v892529 U y = G) ∧ ∀ y : _ → K, (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧
        (∀ O : ValuationSubring K, ((∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ↔ w206144 c O (v892529 U y)) ∧ ∀ γ, (∀ j, v892529 U (fun i => aeval (Sum.elim γ y) (a i)) j =
          ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (v892529 U y j')) ∧ ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin q) O),
            (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) → w206144 c O (v892529 U y) → w206144 c O (v892529 U fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨E⟩ := w779527 N c d (Fin q)
  obtain ⟨F, hF⟩ : ∃ F : Fin q → v288669 N (MvPolynomial ((Fin N × Fin N ⊕ Fin q × Fin q) ⊕ Fin q × w276638 N d) ℚ), ∀ j, F j = w173687 X j := ⟨_, fun _ => rfl⟩
  simp only [w173687] at hF
  refine ⟨E.t, fun l => w236494 U (E.φ l), fun i => (F i.1).coeff i.2.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0, fun K _ _ => ?_⟩
  have f : ∀ (y : _ → K) j, v892529 U y j = w596710 fun α => y (j, α) := fun y j => by
    rw [v892529, w910061, hU, v182749]; exact congrArg w596710 (funext fun α => aeval_X (R := ℚ) y (j, α))
  have m : ∀ (y : _ → K) γ j, v892529 U (fun i : Fin q × w276638 N d => aeval (Sum.elim γ y) ((F i.1).coeff i.2.1)) j =
      ∑ j', C (γ (.inr (j, j'))) * subst (Matrix.of fun i i' => γ (.inl (i, i'))) (v892529 U y j') := fun y γ j => by
    rw [f]
    refine (v182749 (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun α : w276638 N d => (F j).coeff α.1).symm.trans ?_
    rw [w357546 (by rw [hF]; exact .sum _ _ _ fun j' _ => ((w582664 N _ _).2.2.1 _ d (hom _)).C_mul _), hF, v481252 w582664]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [f, v182749]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg w596710 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr (j', α)))]
  refine ⟨fun G h => ⟨fun i => (G i.1).coeff i.2.1, funext fun j => (f _ j).trans (w357546 (h j))⟩, fun y => ⟨funext fun i => ?_, fun O => ?_, fun γ => ⟨m y γ, ?_⟩⟩⟩
  · have k := congrArg (·.coeff i.2.1) (m y (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun k => if k.1 = k.2 then 1 else 0) i.1)
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun k : Fin q × Fin q => if k.1 = k.2 then 1 else 0) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], Finset.sum_eq_single i.1 (fun j _ n => by simp [n.symm]) (by simp), (w582664 N K _).1, f, f] at k
    simpa [v325187] using k
  · rw [E.good K O _ fun j => f y j ▸ hom _]
    refine and_congr ⟨fun h j α => ?_, fun h i => by simpa [f, v325187] using h i.1 i.2.1⟩ (exists_congr fun l => Eq.congr_left (congrArg O.valuation (RingHom.congr_fun
      (show (aeval y : _ →ₐ[ℚ] K).toRingHom.comp (w236494 U) = w236494 (v892529 U y) from ringHom_ext (fun r => by simp) fun i => by simp [w236494, w910061, coeff_map]) (E.φ l))))
    rw [f, v325187]
    split_ifs
    exacts [h _, O.zero_mem]
  · rintro O u v hu w573381 ⟨G, e, r⟩
    refine ⟨fun j => ∑ j', C (v.val j j') * subst u.val (G j'), funext fun j => ?_, (w942729 N c O _ _ G _ u ((w902116 v _).trans ((w841755 N O ⊥ u).2.2.2.2.1 _ G))).1 r⟩
    rw [m, ← e, w910061, v481252 w582664]
    exact Finset.sum_congr rfl fun j' _ => by rw [← w573381, show (Matrix.of fun i i' => γ (.inl (i, i'))) = u.val.map O.subtype from Matrix.ext fun i i' => (hu i i').symm]; rfl

theorem w479638 (tb : w416430) (w942729 : w994444) (w841755 : w582685) (O : ValuationSubring K) {a : O} (u : IsUnit a) {F : w572068 s N K} (h : w675311.w966096 c d O F) : w675311.w966096 c d O (C (a : K) * F) := by
  obtain ⟨F, rfl, r, I, k⟩ := h
  obtain ⟨⟨e, -, t⟩, -⟩ := tb s N d
  have p : ∀ β, w553143 d (C a * F) β = C a * w553143 d F β := fun β => MvPolynomial.ext _ _ fun α => by rw [t, coeff_C_mul, coeff_C_mul, t]
  refine ⟨C a * F, by rw [map_mul, map_C]; rfl, (w942729 N c O _ _ _ _ 1 (Eq.trans (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)) (w841755 N O _ 1).1.symm)).1 r, I, ?_⟩
  · rintro _ ⟨β, rfl⟩
    exact p β ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)
  · rintro _ ⟨β, rfl⟩
    exact (Ideal.unit_mul_mem_iff_mem _ (u.map C)).1 (Ideal.subset_span ⟨β, p β⟩)
  · rw [show w141780 I (C a * F) = a • w141780 I F from Matrix.ext fun x y => by
      simp only [w141780, of_apply, Matrix.smul_apply, pderiv_C_mul, mul_left_comm _ (C a), ← Finset.mul_sum, coeff_C_mul, smul_eq_mul], det_smul]
    exact (u.pow _).mul k

theorem w187845 (f : A →+* B) (x : w141595 s N d → A) : map f (w770926 x) = w770926 fun α => f (x α) := (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)
def w532672 (z : (Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ w141595 s N d → A) : w572068 s N A :=
  C (z (.inl (.inr (0, 0)))) * w547636 (Matrix.of fun i j => z (.inl (.inl (i, j)))) (w770926 fun α => z (.inr α))
attribute [local irreducible] w141595 w770926 w547636
theorem w468274 (ms : w800738) (tb : w416430) (w942729 : w994444) (w841755 : w582685) (w733344 : w296071) (s N c d : ℕ) :
    ∃ (a : w141595 s N d → MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ w141595 s N d) ℚ) (e : Fin N × Fin N ⊕ Fin 1 × Fin 1 → ℚ), ∀ (K : Type) [Field K] [CharZero K] (y : w141595 s N d → K),
      (fun i => aeval (Sum.elim (Rat.cast ∘ e) y) (a i)) = y ∧ ∀ γ, w770926 (fun i => aeval (Sum.elim γ y) (a i)) = C (γ (.inr (0, 0))) * w547636 (Matrix.of fun i j => γ (.inl (i, j))) (w770926 y) ∧
        ∀ (O : ValuationSubring K) (u : GL (Fin N) O) (v : GL (Fin 1) O), (∀ i j, (u.val i j : K) = γ (.inl (i, j))) → (∀ i j, (v.val i j : K) = γ (.inr (i, j))) →
          w675311.w966096 c d O (w770926 y) → w675311.w966096 c d O (w770926 fun i => aeval (Sum.elim γ y) (a i)) := by
  obtain ⟨F, hF⟩ : ∃ F : w572068 s N (MvPolynomial ((Fin N × Fin N ⊕ Fin 1 × Fin 1) ⊕ w141595 s N d) ℚ), F = w532672 X := ⟨_, rfl⟩
  rw [w532672] at hF
  have mu : w294144 d F := fun α k => by
    rw [mem_support_iff, hF, coeff_C_mul] at k
    exact ((ms s N _ _).2.2.2.1 d ((ms s N _ 0).2.2.2.2.1 d _).1).1 _ (mem_support_iff.2 (right_ne_zero_of_mul k))
  refine ⟨fun i => F.coeff i.1, Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1, fun K _ _ y => ?_⟩
  have m : ∀ γ, w770926 (fun i : w141595 s N d => aeval (Sum.elim γ y) (F.coeff i.1)) = C (γ (.inr (0, 0))) * w547636 (Matrix.of fun i j => γ (.inl (i, j))) (w770926 y) := fun γ => by
    refine (w187845 (aeval (Sum.elim γ y) : _ →ₐ[ℚ] K).toRingHom fun i : w141595 s N d => F.coeff i.1).symm.trans ?_
    rw [((ms s N _ F).2.2.2.1 d mu).2.2.2, hF, map_mul, map_C, ((ms s N _ _).2.2.2.2.2.1 K _).1, w187845]
    congr 2
    exacts [aeval_X (R := ℚ) _ _, Matrix.ext fun _ _ => aeval_X (R := ℚ) _ _, congrArg w770926 (funext fun α => aeval_X (R := ℚ) (Sum.elim γ y) (.inr α))]
  refine ⟨funext fun i => ?_, fun γ => ⟨m γ, fun O u v hu w573381 h => ?_⟩⟩
  · have k := congrArg (·.coeff i.1) (m (Rat.cast ∘ Sum.elim (fun k => if k.1 = k.2 then 1 else 0) fun _ => 1))
    rw [show (Matrix.of fun k k' => ((Rat.cast : ℚ → K) ∘ Sum.elim (fun k : Fin N × Fin N => if k.1 = k.2 then 1 else 0) fun _ : Fin 1 × Fin 1 => 1) (.inl (k, k'))) = 1 from
      Matrix.ext fun k k' => by simp [one_apply, apply_ite (Rat.cast : ℚ → K)], (ms s N K _).1] at k
    simpa [((ms s N K 0).2.2.2.2.1 d _).2] using k
  · rw [m, ← w573381, show (Matrix.of fun i i' => γ (.inl (i, i'))) = (Matrix.GeneralLinearGroup.map O.subtype u).val from Matrix.ext fun i i' => (hu i i').symm]
    exact w479638 tb w942729 w841755 O (by simpa using (Matrix.isUnit_iff_isUnit_det _).1 v.isUnit) (w733344 s N c d K O _ _ ((ms s N K 0).2.2.2.2.1 d y).1 (fun i j => ⟨(u.val i j).2, ((u⁻¹).val i j).2⟩) h)
end w675311.D.w979360
