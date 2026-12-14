import P.M92971
import P.M01073
import P.M70710
set_option autoImplicit false

namespace w930540
open MvPolynomial w077334.w618655 w077334.v734797 w456828 w456828.B.Z
open Fintype (card)
namespace w851393
theorem v602622 {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (w429958 M k) := by
  unfold w429958
  exact .pow (Le.mono (.add (.add hk hM) .v952775) (by omega)) (.mul .v952775 (.pow (.add hM .v952775) .v952775))
theorem w884470 {σ : Type} (a b : σ) : v992012 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem w461332 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : w536890 g t) : w536890 g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (w468006 φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def w419095 (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem w606811 {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (w419095 H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, w419095, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem v485831 [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, w854558 k y (w l))
    (b : v992012 k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : w854558 (w429958 M (k + 2)) y a := by
  choose H H0 w448691 w891873 using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (w419095 H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact w236634 (w925887 b _)
    · exact w236634 (w925887 (w448691 l) _)
    · exact w053666 (w108574 (w925887 (w122795 b _) _) (w034423 _)) w747348
    · exact w053666 (w108574 (w925887 (w122795 (w448691 l) _) _) (w034423 _)) w747348)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := w606811.1 s
      have := w361913 (u := c ∘ some) (w390991.1 i) (by
        rintro (_ | t)
        exacts [w251559 (by rintro _ ⟨l, rfl⟩; exact w084747 (p l).1 (p l).2) (w084747 q r), w288192 ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (w606811.2 ⟨w, fun l => ⟨w891873 l, lead i (H0 l)⟩, e, n⟩)⟩
end w851393

theorem v784864 : w655437 := fun L τ κ _ _ _ _ g y w i w735969 w380176 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap w744256.w340002 L).injective
  have : Algebra.IsAlgebraic ℤ w744256.w340002 := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have w807418 : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent w744256.w340002 u → AlgebraicIndependent ℚ u := fun i =>
    w390991.2 (i.restrictScalars (algebraMap ℤ w744256.w340002).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
  have w862646 : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .v952775 x) .v952775) .v952775
  have F : B.w889322 (2 * g) y w := ⟨w807418 i, by omega, fun l => w979580 (h l).2 (by omega)⟩
  have w022064 : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), v992012 (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → w117227 y (T 20 g) a := fun R a j b e n =>
    ⟨w735969.trans (w433651 _ _), w979580 (w851393.v485831 (M := 2 * g + 1) (w807418 i) (fun l => w979580 (h l).2 (by omega)) b e n (by omega))
      (w560616 (3 + 4 + 2) 0 (w851393.v602622 (w862646.v558824 (by omega)) w862646))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨w735969.trans (w433651 _ _), w979580 (B.v784864 L τ κ _ y w a F (w179871 (t := w) id q (by omega)))
      (w560616 (8 + (3 + 1)) 0 (Le.T 8 (w862646.v558824 (by omega))))⟩,
    fun a w507647 ⟨_, H, H0, b, e⟩ => w022064 H a (optionEquivLeft ℤ κ H).natDegree (w236634 b) e (lead (w807418 w507647) H0),
    fun n => w979580 (F.v616128 (u := w) (k := 2 * g + 1) (fun l => w039935 l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars w744256.w340002))
      (w560616 (3 + 4 + 2) 0 (w851393.v602622 (.mul .v952775 (.mul .v952775 x)) w862646)),
    fun g1 t => ⟨w735969, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), w236634 (w851393.w884470 _ _), by simp⟩,
    fun c e => ⟨w735969, w336717 (f := fun _ : Unit => none) (fun _ _ _ => rfl) (w851393.w461332 (algebraMap w744256.w340002 L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact w022064 R a j ((w283160 κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((w788286 a w R).symm.trans e) hj
end w930540
