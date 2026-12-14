import P.M86950
import P.M49851
import P.M89954
import P.M07005
import P.M15703
set_option autoImplicit false

namespace w858682.w338377
open MvPolynomial w456828 w456828.B w456828.B.Z w439130.V.w618655 w439130.v734797 NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] w456828.w731930
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem w344779 {w : κ → L} {S : τ → κ} (F : w889322 g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : v992012 g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, v992012 (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (w582664 S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := w884758 (MvPolynomial Λ L)
  have I := w338377.gen (w390991.1 F.1) i
  have n := F.2.1
  have a : ∀ l, w854558 g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := w468006 (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, w320933] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.v784864 K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨w390991.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine w336717 (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), w236634 (w053666 (w034423 _) (w034423 _)), by simp⟩⟩
    ⟨P, 1, w236634 b, w747348, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := w844389 o e
  have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
  have l : 3 * g + 2 ≤ T 2 g := w560616 2 0 (.add (.mul .v952775 x) .v952775)
  replace s : v992012 (T 11 g) H := w236634 s (w938509 l)
  refine ⟨W, w236634 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (w190780 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (w560616 5 11 (.add (.mul .v952775 (.pow
      (.add (.v570375 le_rfl) .v952775) (.v570375 (w161764 (le_trans ?_ l))))) (.v570375 le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (w582664 S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((w695394 (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (v485831 (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; w084747 e (lead (w576049 _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := w269440 I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem v602622 {k : ℕ} (h : 4 ≤ k) : w429958 (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := w560616 4 0 (.mul .v952775 (.pow (.add x .v952775) .v952775))
  have b : g + 1 ≤ T 1 g := w560616 1 0 (.add x .v952775)
  exact w560616 4 k (.pow (.add (.add (.v570375 le_rfl) (.v570375 (w161764 b))) .v952775) (.v570375 (w161764 a)))
theorem w427780 (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), w179820 (T 31 g) mu ∧
    ∀ Q, v992012 g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := w472507.w074208 Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .v570375 (w433651 _ g)
  replace n := n.trans (w938509 (w560616 1 0 (n := 1) (.add x (x.v558824 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, v992012 (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, w236634 ((w283160 Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (w560616 1 10 (.mul (.v570375 ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact w236634 (w053666 (w108574 (w034423 _) (w925887 b _)) w747348) (w560616 2 11 (.add (.add .v952775 (.v570375 le_rfl)) .v952775))
      · exact w236634 (w925887 ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (w433651 _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← w468006, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := v602622 (k := 13) (by omega)
  generalize w429958 (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (w560616 2 17 (.pow (.v570375 e) (.v570375 (w560616 1 0 (.add x .v952775)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := w750059 (y ∘ some) (B := T 22 g) fun l => (w005041 (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (w117147 3 19 (.exp (.mul (.v508012 (.v570375 (w560616 2 17 (.pow (.v570375 e) .v952775)))) (.v508012 (.v570375 d)))))
  have N : (T 22 g).factorial ≤ T 24 g := w560616 2 22 (.v576702 (.v570375 le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .v570375 (w161764 (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← w468006 j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨w560616 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, w161764 N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).v576702.mul (((Le.mul (j := 0) (.v570375 N) (.v570375 N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact w560616 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : w179820 g mu) (c : card Λ ≤ g) {ρ} (b : v992012 g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : w536890 (T 9 g) t := by
  obtain ⟨d, -, N, w314287, n, s⟩ := s
  choose m m0 w470490 w457948 w871141 using fun l => w455305 (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .v570375 (h.trans (w433651 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact w236634 (w925887 b _) (w433651 _ _)
    · exact w236634 (w053666 (w108574 (w034423 _) (w925887 (C.w193593.w196963 b a) _)) w747348) (w560616 2 0 (.add (.add .v952775 (x le_rfl)) .v952775))
    show v992012 _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine w236634 ((w283160 _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (w560616 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .v952775) (x d)) (.mul (x le_rfl) (.add (x n) .v952775))) (Finset.card_range _ ▸ .add (x ((w457948 l).trans d)) .v952775)))
    rw [smul_eq_C_mul]
    exact w108574 (w932599 (w871141 l i)) (w236634 (C.w193593.w590029 (w108574 (w932599 (g := N) Nat.lt_two_pow_self.le) (w034423 _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((w457948 l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (v010477 (v777704 (w390991.1 i) fun l => w338377.v784864 w314287 ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, w236634 q (v602622 (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (w468006 j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [w470490, map_zero, map_mul, map_natCast] at this

theorem w573453 : w865545 := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W w188202 z r using fun a => w344779 f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := w427780 lam (c.trans (w433651 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := w884758 L
  have I := w390991.1 (w576049 ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := w938509 le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (w468006 (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.w193593.w196963 (w122795 (w188202 a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨w161764 (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (w161764 l)), s.2.2.imp fun N n =>
    ⟨n.1, w161764 (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => v509967 (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := v454453 fun c e => (r (some a) K c _ lam I ((w788286 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine w186667 (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((w788286 _ _ _).trans ((w695394 _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, w314287, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((w468006 j _ _).trans (v010477 (v777704 (w390991.1 (w576049 φ f.1)) fun l =>
      (w338377.v784864 w314287 (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (w468006 j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (v010477 (v777704 I fun l => w014151 _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((w788286 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := v509967 (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [w695394, o, ← w788286, Polynomial.eval₂_at_zero] at v
    exact w979580 (fin s (c.trans ((w433651 16 g).trans (w433651 _ _))) (w236634 (w122795 (w188202 none) 0) (w433651 _ _)) q j v) (w161764 (w938509 l))
end w858682.w338377
