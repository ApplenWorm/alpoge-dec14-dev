import P.M28939
import P.M95799
import P.M35202
import P.M50363

set_option autoImplicit false
noncomputable section
namespace w056784.K
open MvPolynomial Finset w810138.w250134
open w299695 (w524132 E w731930 Le)
open w598703 (w634623)

variable {α σ τ Ω : Type} [Field Ω] [Algebra ℂ Ω]

def w385834 (R : ℕ) (S : σ → ℂ) (x : σ → Ω) : Prop := (∀ P : MvPolynomial σ ℂ, aeval x P = 0 → aeval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, w418758 f R (2 ^ R) → aeval S f = 0 → aeval x f = 0
def v156970 (m : Polynomial (MvPolynomial α ℤ)) (s : ℕ) : Prop := ∀ k, w418758 (m.coeff k) s (2 ^ s)

theorem w264953 {f : MvPolynomial σ ℤ} {s s' : ℕ} (h : w418758 f s (2 ^ s)) (l : s ≤ s') : w418758 f s' (2 ^ s') :=
  h.mono l (pow_le_pow_right₀ one_le_two l)
theorem w542446 (s : ℕ) : w418758 (0 : MvPolynomial σ ℤ) s (2 ^ s) := fun t ρ _ _ => by
  rw [map_zero, norm_zero]; positivity

theorem w385834.comp {R R' : ℕ} {S : σ → ℂ} {x : σ → Ω} (h : w385834 R S x) (l : R' ≤ R) (e : τ → σ) : w385834 R' (S ∘ e) (x ∘ e) := by
  refine ⟨fun P u => ?_, fun f u v => ?_⟩
  · rw [← aeval_rename] at u ⊢; exact h.1 _ u
  · rw [← aeval_rename] at v ⊢
    exact h.2 _ (fun t ρ a b => by rw [aeval_rename]; exact w264953 u l _ ρ a fun i => b _) v

theorem w385834.int {R : ℕ} {S : σ → ℂ} {x : σ → Ω} (h : w385834 R S x) {f : MvPolynomial σ ℤ} (u : aeval x f = 0) :
    aeval S f = 0 := by
  have := h.1 (map (algebraMap ℤ ℂ) f)
  simp only [aeval_map_algebraMap] at this
  exact this u

theorem w788286 {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (u : A) (z : σ → A) (Q : MvPolynomial (Option σ) k) :
    aeval (fun o => o.elim u z) Q = (optionEquivLeft k σ Q).eval₂ (aeval z : _ →ₐ[k] A).toRingHom u :=
  (RingHom.congr_fun (show (Polynomial.eval₂RingHom (aeval z : _ →ₐ[k] A).toRingHom u).comp
    (optionEquivLeft k σ).toRingEquiv.toRingHom = (aeval fun o : Option σ => o.elim u z : _ →ₐ[k] A).toRingHom from
    ringHom_ext (fun c => by simp [optionEquivLeft_C]) fun o => by
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]) Q).symm

theorem v485831 {A L : Type} [CommRing A] [Field L] [IsAlgClosed L] (φ : A →+* L) (β : A →+* ℂ) (hφ : Function.Injective φ)
    {m : Polynomial A} (lc : β m.leadingCoeff ≠ 0) {u : ℂ} (h : m.eval₂ β u = 0) :
    ∃ y, m.eval₂ φ y = 0 ∧ ∀ p : Polynomial A, p.eval₂ φ y = 0 → p.eval₂ β u = 0 := by
  obtain ⟨S, χ, ψ, h1, h2, h3⟩ := w510821.R.spec φ β hφ lc
  have e1 := RingHom.ext (f := S.subtype.comp χ) h1
  have e2 := RingHom.ext (f := ψ.comp χ) h2
  have h4 := (IsAlgClosed.splits ((m.map χ).map S.subtype)).eq_prod_roots
  have h5 : ∀ r ∈ ((m.map χ).map S.subtype).roots, m.eval₂ φ r = 0 := fun r hr => by
    rw [← e1, ← Polynomial.eval_map, ← Polynomial.map_map]; exact (Polynomial.mem_roots'.1 hr).2
  generalize ((m.map χ).map S.subtype).roots = s at h4 h5
  lift s to Multiset S using fun r hr => h3 _ r dvd_rfl (h5 r hr)
  have w911673 : m.map χ = Polynomial.C (χ m.leadingCoeff) * (s.map fun r => Polynomial.X - Polynomial.C r).prod :=
    Polynomial.map_injective S.subtype Subtype.val_injective (h4.trans (by
      rw [Polynomial.map_map, Polynomial.leadingCoeff_map_of_injective (e1 ▸ hφ)]
      simp [Polynomial.map_multiset_prod]))
  rw [← e2, ← Polynomial.eval₂_map, w911673, Polynomial.eval₂_mul, Polynomial.eval₂_C, h2, mul_eq_zero_iff_left lc,
    Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h
  obtain ⟨r, hr, w376869⟩ := Multiset.mem_map.1 h
  obtain rfl : u = ψ r := sub_eq_zero.1 (by simpa using w376869)
  refine ⟨r, h5 _ (Multiset.mem_map_of_mem _ hr), fun p v => ?_⟩
  rw [← e2, ← Polynomial.hom_eval₂, show p.eval₂ χ r = 0 from Subtype.ext
    ((Polynomial.hom_eval₂ p χ S.subtype r).trans (by rw [e1]; exact v)), map_zero]

theorem w086907 [IsAlgClosed Ω] {a : α → ℂ} {x : α → Ω} (h : ∀ P : MvPolynomial α ℂ, aeval x P = 0 → aeval a P = 0)
    {B : Type} [CommRing B] (j : B →+* MvPolynomial α ℂ) {m : Polynomial B} (lc : aeval a (j m.leadingCoeff) ≠ 0) {u : ℂ}
    (hu : m.eval₂ ((aeval a : _ →ₐ[ℂ] ℂ).toRingHom.comp j) u = 0) :
    ∃ y, m.eval₂ ((aeval x : _ →ₐ[ℂ] Ω).toRingHom.comp j) y = 0 ∧ ∀ P : MvPolynomial (Option α) ℂ,
      aeval (fun o => o.elim y x) P = 0 → aeval (fun o => o.elim u a) P = 0 := by
  obtain ⟨A, _, π, φ, β, h1, h2, h3⟩ : ∃ (A : Type) (_ : CommRing A) (π : MvPolynomial α ℂ →+* A) (φ : A →+* Ω)
      (β : A →+* ℂ), Function.Injective φ ∧ φ.comp π = (aeval x : _ →ₐ[ℂ] Ω).toRingHom ∧
        β.comp π = (aeval a : _ →ₐ[ℂ] ℂ).toRingHom :=
    ⟨_, _, Ideal.Quotient.mk _, _, Ideal.Quotient.lift _ (aeval a : _ →ₐ[ℂ] ℂ).toRingHom h,
      RingHom.kerLift_injective (aeval x : _ →ₐ[ℂ] Ω).toRingHom, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  have l1 : β ((π.comp j) m.leadingCoeff) ≠ 0 := (RingHom.congr_fun h3 _).trans_ne lc
  obtain ⟨y, w223984, y2⟩ := v485831 φ β h1 (m := m.map (π.comp j)) (u := u) (by
    rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ fun v => l1 (by rw [v, map_zero])]) (by
    rwa [Polynomial.eval₂_map, ← RingHom.comp_assoc, h3])
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, h2] at w223984
  refine ⟨y, w223984, fun P v => ?_⟩
  have := y2 ((optionEquivLeft ℂ α P).map π)
  rw [Polynomial.eval₂_map, Polynomial.eval₂_map, h2, h3, ← w788286, ← w788286] at this
  exact this v

omit [Algebra ℂ Ω] in
theorem v040221 {a : α → ℂ} {u : ℂ} {x : α → Ω} {y : Ω} {Y Y' N : ℕ}
    (hx : ∀ g : MvPolynomial α ℤ, w418758 g Y' (2 ^ Y') → aeval a g = 0 → aeval x g = 0)
    (hm : ∀ f, f.natDegree < N → v156970 f Y' → w634623 a u f = 0 → aeval a f.leadingCoeff ≠ 0 → ∃ m, m.natDegree ≤ f.natDegree ∧
      v156970 m Y ∧ w634623 a u m = 0 ∧ w634623 x y m = 0 ∧ aeval x m.leadingCoeff ≠ 0) (n : ℕ) :
    n ≤ N → ∀ s f, s + n * (Y + 1) ≤ Y' → f.natDegree < n → v156970 f s → w634623 a u f = 0 → w634623 x y f = 0 := by
  induction n with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn s f h1 h2 h3 h4
    rw [add_one_mul] at h1
    by_cases c : aeval a f.leadingCoeff = 0
    · have e : ∀ (F : Type) [Field F] (t : α → F) (v : F), aeval t f.leadingCoeff = 0 →
          w634623 t v f = w634623 t v f.eraseLead := fun F _ t v h => by
        conv_lhs => rw [← f.eraseLead_add_C_mul_X_pow]
        rw [w634623, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C]
        exact add_eq_left.2 (mul_eq_zero_of_left h _)
      rw [e _ x y (hx _ (w264953 (h3 _) (by omega)) c)]
      rcases f.eraseLead_natDegree_lt_or_eraseLead_eq_zero with v | v
      · refine ih (by omega) s _ (by omega) (by omega) (fun k => ?_) ((e _ a u c).symm.trans h4)
        rw [Polynomial.eraseLead_coeff]
        split_ifs
        exacts [w542446 s, h3 k]
      · rw [v, w634623, Polynomial.eval₂_zero]
    obtain ⟨m, m1, w066881, w894543, w258653, w743280⟩ := hm f (by omega) (fun k => w264953 (h3 k) (by omega)) h4 c
    have d := Polynomial.natDegree_cancelLeads_lt_of_natDegree_le_natDegree m1 (Nat.pos_of_ne_zero fun v => c (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero v, w634623, Polynomial.eval₂_C] at h4
      rwa [Polynomial.leadingCoeff, v]))
    have e : ∀ (F : Type) [Field F] (t : α → F) (v : F), w634623 t v m = 0 →
        w634623 t v (m.cancelLeads f) = aeval t m.leadingCoeff * w634623 t v f := fun F _ t v h => by
      rw [w634623] at h
      rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le m1, pow_zero, mul_one, w634623, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_mul, h, mul_zero, sub_zero, Polynomial.eval₂_C]
      rfl
    refine (mul_eq_zero.1 ((e _ x y w258653).symm.trans (ih (by omega) (s + Y + 1) _ (by omega) (by omega) (fun k => ?_)
      (by rw [e _ a u w894543, h4, mul_zero])))).resolve_left w743280
    rw [Polynomial.cancelLeads, Nat.sub_eq_zero_of_le m1, pow_zero, mul_one, mul_assoc, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    refine ((((w066881 _).mul (h3 k)).mono (add_comm Y s).le le_rfl).v121055 ((h3 _).mul (D' := Y) (B' := 2 ^ Y) ?_)).mono
      (Nat.le_succ _) (le_of_eq (by ring))
    split_ifs
    exacts [w066881 _, w542446 Y]

theorem v928440 [Fintype σ] {f : MvPolynomial σ ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    f.support.card ≤ (D + 1) ^ Fintype.card σ := by
  classical
  exact (card_le_card_of_injOn (t := Fintype.piFinset fun _ => range (D + 1)) DFunLike.coe (fun m hm => mem_coe.2
    (Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans
      ((degreeOf_le_totalDegree _ _).trans h))))) DFunLike.coe_injective.injOn).trans_eq (by simp)

theorem w681340 {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : f.totalDegree ≤ D) (h' : ∀ μ, |((f.coeff μ : ℤ) : ℝ)| ≤ B) :
    w418758 f D (f.support.card * B) := by
  have := w418758.v078602 f.support (f := fun μ => monomial μ (f.coeff μ)) (D := D) (B := B) fun μ hμ t ρ a b => by
    rw [aeval_monomial, norm_mul, Finsupp.prod, norm_prod]
    refine mul_le_mul (by simpa using h' μ) ((prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (b i) _)).trans ?_) (prod_nonneg fun _ _ => norm_nonneg _)
      ((abs_nonneg _).trans (h' μ))
    rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ a ((le_totalDegree hμ).trans h)
  rwa [← f.as_sum] at this

theorem v010477 [Fintype α] {R : ℕ} {f : MvPolynomial (Option α) ℤ} (h : w418758 f R (2 ^ R)) (hα : Fintype.card α ≤ R) :
    (optionEquivLeft ℤ α f).natDegree ≤ R ∧ v156970 (optionEquivLeft ℤ α f) ((R + 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := w172155.v527400 _ f _ _ h
  refine ⟨(natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans h1), fun k => ?_⟩
  have h3 := (totalDegree_coeff_optionEquivLeft_le _ _ f k).trans h1
  refine (w681340 h3 (B := 2 ^ R) fun μ => by rw [optionEquivLeft_coeff_coeff]; exact h2 _).mono (by nlinarith) ?_
  have h4 := (v928440 h3).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans (Nat.pow_le_pow_right (by positivity) hα))
  exact_mod_cast (Nat.mul_le_mul_right _ h4).trans (by
    rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith))

theorem v122109 [IsAlgClosed Ω] [Fintype α] {R : ℕ} (hR : w524132 R) (hα : Fintype.card α ≤ R) {a : α → ℂ} (u : ℂ) {x : α → Ω}
    (h : w385834 (w731930 5 R) a x) : ∃ y, w385834 R (fun o : Option α => o.elim u a) fun o => o.elim y x := by
  have w579066 : ((R + 1) ^ 2) ^ (R + 3) ≤ w731930 5 R :=
    Le.pow (Le.pow (j := 1) (Le.add (Le.v570375 le_rfl) Le.v952775) Le.v952775) (Le.add (Le.v570375 le_rfl) Le.v952775) hR
  have w247127 : R + 3 ≤ (R + 1) ^ 2 := by have : 65536 ≤ R := hR; nlinarith
  have co := fun f u => @v010477 α _ R f u hα
  generalize (R + 1) ^ 2 = W, w731930 5 R = Z at *
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → Prop, ∀ i d, G i d ↔ ∃ m, m.natDegree < d ∧ v156970 m (W ^ (i + 1)) ∧ w634623 a u m = 0 ∧
    aeval a m.leadingCoeff ≠ 0 := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨i, d, hi, g1, g2⟩ : ∃ i d, i + d = R + 1 ∧ (i = 0 ∨ G i (d + 1)) ∧ ¬ G (i + 1) d := by
    by_contra! c
    have : ∀ i d, i + d = R + 1 → G (i + 1) d := fun i => by
      induction i with
      | zero => exact fun d e => c 0 d e (.inl rfl)
      | succ i ih => exact fun d e => c _ d e (.inr (ih _ (by omega)))
    exact ((hG _ _).1 (this _ 0 rfl)).elim fun _ v => Nat.not_lt_zero _ v.1
  have e : ∀ (F : Type) [Field F] [Algebra ℂ F] (t : α → F), (aeval t : _ →ₐ[ℂ] F).toRingHom.comp (map (algebraMap ℤ ℂ)) =
      (aeval t : _ →ₐ[ℤ] F).toRingHom := fun F _ _ t => RingHom.ext fun f => aeval_map_algebraMap ℂ t f
  obtain ⟨y, w223984, y2⟩ : ∃ y : Ω, (∀ P : MvPolynomial (Option α) ℂ, aeval (fun o => o.elim y x) P = 0 →
      aeval (fun o => o.elim u a) P = 0) ∧ (i = 0 ∨ ∃ m, m.natDegree ≤ d ∧ v156970 m (W ^ (i + 1)) ∧ w634623 a u m = 0 ∧
        w634623 x y m = 0 ∧ aeval x m.leadingCoeff ≠ 0) := by
    rcases g1 with g1 | g1
    · exact (w086907 h.1 C (m := Polynomial.X - Polynomial.C u) (u := u) (by simp) (by simp)).imp fun y v => ⟨v.2, .inl g1⟩
    · obtain ⟨m, m1, w066881, w894543, w258653⟩ := (hG _ _).1 g1
      obtain ⟨y, v1, v2⟩ := w086907 h.1 (map (algebraMap ℤ ℂ)) (m := m) (u := u) (by rwa [aeval_map_algebraMap])
        (by rw [e]; exact w894543)
      rw [e] at v1
      exact ⟨y, v2, .inr ⟨m, by omega, w066881, w894543, v1, mt h.int w258653⟩⟩
  refine ⟨y, w223984, fun f f1 f2 => ?_⟩
  rw [w788286] at f2 ⊢
  have p1 : W ≤ W ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) W
  refine v040221 (N := R + 1) (Y := W ^ (i + 1)) (Y' := W ^ (i + 1 + 1)) (fun g v => h.2 g (w264953 v ((Nat.pow_le_pow_right
    (by omega) (by omega)).trans w579066))) (fun f v1 v2 v3 w490815 => ?_) _ le_rfl W _ (by
      rw [pow_succ' W (i + 1)]; exact le_trans (by rw [mul_add_one, add_mul, add_mul]; omega) (Nat.mul_le_mul_right _ w247127))
    (Nat.lt_succ_of_le (co f f1).1) (co f f1).2 f2
  have := not_lt.1 fun v => g2 ((hG _ _).2 ⟨f, v, v2, v3, w490815⟩)
  exact (y2.resolve_left (by omega)).imp fun m v => ⟨v.1.trans this, v.2⟩

theorem v896483 [IsAlgClosed Ω] [Fintype α] {a : α → ℂ} {x : α → Ω} (n : ℕ) : ∀ R, w524132 R → Fintype.card α + n ≤ R →
    ∀ b : Fin n → ℂ, w385834 (w731930 (5 * n) R) a x → ∃ y, w385834 R (Sum.elim a b) (Sum.elim x y) := by
  induction n with
  | zero =>
    refine fun R _ _ b h => ⟨Fin.elim0, ?_⟩
    convert h.comp (w299695.w765902 _ R) (Sum.elim id Fin.elim0) using 1 <;>
      exact _root_.funext (Sum.rec (fun _ => rfl) fun i : Fin 0 => i.elim0)
  | succ n ih =>
    intro R hR c b h
    obtain ⟨y, hy⟩ := ih _ (hR.w731930 5) (le_trans (by omega) (w299695.w765902 5 R)) (Fin.tail b) (by rwa [w299695.w506559])
    obtain ⟨z, hz⟩ := v122109 hR (by simp; omega) (b 0) hy
    refine ⟨Fin.cons z y, ?_⟩
    convert hz.comp le_rfl (Sum.elim (fun i => some (.inl i)) (Fin.cons none fun j => some (.inr j))) using 1 <;>
      exact _root_.funext (Sum.rec (fun _ => rfl) (Fin.cases rfl fun _ => rfl))

theorem w055653 {R : ℕ} {S : σ → ℂ} {x : σ → Ω} {q : Ideal (MvPolynomial σ ℂ)} (hq : q.IsPrime)
    (h : ∀ P, aeval x P = 0 ↔ P ∈ q) : w688599 R S q ↔ w385834 R S x := by
  have e : ∀ f, map (Int.castRingHom ℂ) f ∈ q ↔ aeval x f = 0 := fun f =>
    (h _).symm.trans (Eq.congr_left (aeval_map_algebraMap ℂ x f))
  simp only [w688599, w385834, h, e, hq, true_and]
  rfl

theorem w951185 {β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : w524132 R) (hα : Fintype.card α ≤ R + R) (hβ : Fintype.card β ≤ R)
    {a : α → ℂ} (b : β → ℂ) {q' : Ideal (MvPolynomial α ℂ)} (h : w688599 (E 2 R) a q') :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x : α → L) (y : β → L), w385834 R (Sum.elim a b) (Sum.elim x y) ∧
      ∀ P, aeval x P = 0 ↔ P ∈ q' := by
  have := h.1
  obtain ⟨F, _, _, x, hx⟩ := w510821.R.w341665 q'
  have e : ∀ P, aeval (fun i => IsScalarTower.toAlgHom ℂ F (AlgebraicClosure F) (x i)) P = 0 ↔ P ∈ q' := fun P => by
    rw [← comp_aeval_apply, map_eq_zero, hx]
  have w575353 : 65536 ≤ R := hR
  have r1 : 3 * R ≤ w731930 1 R := Le.mul Le.v952775 (Le.v570375 le_rfl) hR
  have r2 : w731930 (5 * Fintype.card β) (w731930 1 R) ≤ E 2 R :=
    (w299695.w506559 _ 1 R).trans_le ((w299695.w249048 (by omega) R).trans (w299695.v480059 hR le_rfl))
  obtain ⟨y, hy⟩ := v896483 _ _ (hR.w731930 1) (by omega) (b ∘ (Fintype.equivFin β).symm) (((w055653 h.1 e).1 h).comp r2 id)
  refine ⟨_, _, _, _, y ∘ Fintype.equivFin β, ?_, e⟩
  convert hy.comp (w299695.w765902 1 R) (Sum.map id (Fintype.equivFin β)) using 1 <;>
    exact _root_.funext (Sum.rec (fun _ => rfl) fun j => by simp)

theorem w113447 : w697402 := fun α β _ _ R hR hα hβ a b q' h => by
  obtain ⟨L, _, _, x, y, h1, h2⟩ := w951185 hR (by omega) hβ b h
  exact ⟨RingHom.ker (aeval (Sum.elim x y)), (w055653 (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 h1, fun P => by
    rw [RingHom.mem_ker, aeval_rename, ← h2]; rfl⟩

end w056784.K
