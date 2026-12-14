import P.M24443

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311.w441084

theorem hom {A : Type} [CommRing A] {M : ℕ} (b : Fin M) (f : v288669 M A) : ∃ e₀ : ℕ, ∀ e, ∃ F : v288669 M A, e₀ ≤ e →
    F.IsHomogeneous e ∧ ∀ (K : Type) [Field K] (φ : A →+* K) (w : Fin M → K), w b ≠ 0 →
      eval₂ φ w F = w b ^ e * eval₂ φ (fun i => w i / w b) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun e => ⟨C a * X b ^ e, fun _ => ⟨(isHomogeneous_X_pow b e).C_mul a, fun K _ φ w _ => by simp [mul_comm]⟩⟩⟩
  | add p q hp hq =>
    obtain ⟨e₁, h₁⟩ := hp
    obtain ⟨e₂, h₂⟩ := hq
    refine ⟨e₁ + e₂, fun e => ?_⟩
    obtain ⟨F₁, k₁⟩ := h₁ e
    obtain ⟨F₂, k₂⟩ := h₂ e
    refine ⟨F₁ + F₂, fun he => ⟨(k₁ (by omega)).1.add (k₂ (by omega)).1, fun K _ φ w hw => ?_⟩⟩
    rw [eval₂_add, eval₂_add, mul_add, (k₁ (by omega)).2 K φ w hw, (k₂ (by omega)).2 K φ w hw]
  | mul_X p i hp =>
    obtain ⟨e₁, h₁⟩ := hp
    refine ⟨e₁ + 1, fun e => ?_⟩
    obtain ⟨F, k⟩ := h₁ (e - 1)
    refine ⟨F * X i, fun he => ?_⟩
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [Nat.add_sub_cancel] at k
    refine ⟨(k (by omega)).1.mul (isHomogeneous_X _ i), fun K _ φ w hw => ?_⟩
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, (k (by omega)).2 K φ w hw, pow_succ]
    field_simp

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem w219833 {ι : Type} (B : Subalgebra E L) (ξ : ι → B) (f : MvPolynomial ι E) :
    ((aeval ξ f : B) : L) = aeval (fun j => (ξ j : L)) f := comp_aeval_apply (f := ξ) B.val f

theorem w537204 {M : ℕ} (I : Ideal (v288669 M E)) (z : Fin M → L) (w902116 : ∀ (f : v288669 M E) (k : ℕ), f.IsHomogeneous k → aeval z f = 0 → v795985 I f)
    (b : Fin M) (hz : z b ≠ 0) (B : Subalgebra E L) (hB : B = Algebra.adjoin E (Set.range fun i => z i / z b)) :
    ∃ (e₀ : L → ℕ) (w387038 : L → ℕ → v288669 M E), (∀ t ∈ B, ∀ e, e₀ t ≤ e → (w387038 t e).IsHomogeneous e ∧ aeval z (w387038 t e) = z b ^ e * t) ∧
      ∀ (K : Type) [Field K] (φ : E →+* K) (w : Fin M → K), w662836 I φ w → w b ≠ 0 → ∃ χ : B →+* K,
        (∀ c, χ (algebraMap E B c) = φ c) ∧ ∀ (t : B) e, e₀ t ≤ e → eval₂ φ w (w387038 t e) = w b ^ e * χ t := by
  classical
  choose e₁ F hF using fun f : v288669 M E => hom b f
  have ex : ∀ t : L, ∃ f : v288669 M E, t ∈ B → aeval (fun i => z i / z b) f = t := fun t => by
    by_cases h : t ∈ B
    · rw [hB, Algebra.adjoin_range_eq_range_aeval] at h
      obtain ⟨f, hf⟩ := h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using ex
  refine ⟨fun t => e₁ (f t), fun t e => F (f t) e, fun t ht e he => ⟨(hF _ e he).1, ?_⟩, fun K _ φ w hw hb => ?_⟩
  · rw [aeval_def, (hF _ e he).2 L _ z hz, ← aeval_def, hf t ht]
  have mem : ∀ i, z i / z b ∈ B := fun i => hB ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : v288669 M E →ₐ[E] B, ∀ g, (π g : L) = aeval (fun i => z i / z b) g :=
    ⟨aeval fun i => ⟨_, mem i⟩, fun g => w219833 B _ g⟩
  have w344810 : Function.RightInverse (fun t : B => f t) (π : v288669 M E →+* B) := fun t => Subtype.ext ((hπ _).trans (hf t t.2))
  have ker : RingHom.ker (π : v288669 M E →+* B) ≤ RingHom.ker (eval₂Hom φ fun i => w i / w b) := fun g hg => by
    have h0 : aeval (fun i => z i / z b) g = 0 := (hπ g).symm.trans (congrArg Subtype.val (RingHom.mem_ker.1 hg))
    obtain ⟨h1, h2⟩ := hF g _ le_rfl
    obtain ⟨s, hs⟩ := w902116 _ _ h1 (by rw [aeval_def, h2 L _ z hz, ← aeval_def, h0, mul_zero]) b
    have := hw.2 _ hs
    rw [eval₂_mul, eval₂_pow, eval₂_X, h2 K φ w hb] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hb))).resolve_left (pow_ne_zero _ hb)
  obtain ⟨χ, hχ⟩ : ∃ χ : B →+* K, ∀ g, χ (π g) = eval₂ φ (fun i => w i / w b) g :=
    ⟨(π : v288669 M E →+* B).liftOfRightInverse _ w344810 ⟨_, ker⟩, fun g => RingHom.liftOfRightInverse_comp_apply _ _ w344810 ⟨_, ker⟩ g⟩
  refine ⟨χ, fun c => ?_, fun t e he => ?_⟩
  · rw [← π.commutes, hχ, algebraMap_eq, eval₂_C]
  · rw [(hF _ e he).2 K φ w hb, ← hχ]
    exact congrArg (fun s => w b ^ e * χ s) (w344810 t)

theorem w264795 (B : Subalgebra E L) [IsIntegrallyClosed B] [IsFractionRing B L] {t : L} {a : ℕ} (ha : 0 < a)
    (h : ∀ O : ValuationSubring L, (∀ s ∈ B, s ∈ O) → t ^ a ∈ O) : t ∈ B := by
  have i : IsIntegral B (t ^ a) := by
    by_contra n
    haveI : IsIntegrallyClosedIn (integralClosure B L).toSubring L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure B L) L)
    obtain ⟨O, le, o⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure B L).toSubring) (x := t ^ a) n
    exact o (h O fun s hs => le (isIntegral_algebraMap (R := B) (A := L) (x := ⟨s, hs⟩)))
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := L)).1 (IsIntegral.of_pow ha i)
  exact y.2

theorem v108763 {r n : ℕ} (M : Matrix (Fin r × Fin n) (Fin r × Fin n) L) (h : ∀ u v, u.1 ≠ v.1 → M u v = 0) :
    M.det = ∏ i, (Matrix.of fun j j' => M (i, j) (i, j')).det := by
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin n) (Fin r)) M]
  congr 1
  ext ⟨j, i⟩ ⟨j', i'⟩
  rw [Matrix.blockDiagonal_apply']
  split_ifs with q
  · subst q
    rfl
  · exact h _ _ q

theorem v828609 {α β : Type} [Finite α] [Finite β] (P : α → β → Prop) : ∃ (q : ℕ) (c : Fin q → α) (S : Fin q → β),
    (∀ i, P (c i) (S i)) ∧ ∀ c' S', P c' S' → ∃ i, c i = c' ∧ S i = S' := by
  obtain ⟨q, ⟨ε⟩⟩ := Finite.exists_equiv_fin {u : α × β // P u.1 u.2}
  exact ⟨q, fun i => (ε.symm i).1.1, fun i => (ε.symm i).1.2, fun i => (ε.symm i).2, fun c' S' h =>
    ⟨ε ⟨(c', S'), h⟩, by simp, by simp⟩⟩

theorem top {M : ℕ} (z : Fin M → L) (b : Fin M) (B : Subalgebra E L) (hB : B = Algebra.adjoin E (Set.range fun i => z i / z b))
    [IsFractionRing B L] : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤ := eq_top_iff.2 fun w _ => by
  obtain ⟨s, t, -, rfl⟩ := IsFractionRing.div_surjective (A := B) w
  have le : B ≤ (IntermediateField.adjoin E {w | ∃ i j, w = z i / z j}).toSubalgebra := hB ▸ Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨i, b, rfl⟩)
  exact div_mem (le s.2) (le t.2)

end w675311.w441084
