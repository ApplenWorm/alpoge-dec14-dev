import P.M56581
import P.M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.C.w812906
open Matrix MvPolynomial K K.P w060607
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] w857491
omit [Fintype τ] in
theorem w059609 {f : MvPolynomial τ ℤ} (p : v071449 R f) (l : 2 ≤ R) (t : τ) : v071449 (w857491^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (w180749 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact w722621 (p.2 _) (w511838 (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact w031921 ((by omega : 1 ≤ R).trans (w180749 4 _))
class v080436 (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.v836415 j
  h : ∃ f : MvPolynomial τ ℤ, v071449 (c.v836415 j) f ∧ a = aeval υ f
namespace v080436
theorem up (h : v080436 c υ a i) (l : i ≤ j := by omega) : v080436 c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨w172116 q.1 (c.up l), q.2⟩⟩
theorem v376620 (k : ℕ) [h : v080436 c υ a j] (l : j ≤ k := by decide) : v080436 c υ a k := h.up l
theorem v910903 [h : w219439 c (Fintype.card τ) k] (t : τ) : v080436 c υ (υ t) k := ⟨h.le, X t, w913296 (v224196 (c.w774495 k)) t, (aeval_X _ _).symm⟩
section
variable [w219439 c (Fintype.card τ) k]
instance int {z : ℤ} [h : w219439 c z.natAbs i] : v080436 c υ (z : U) (max k i) := ⟨o097893 c _ _, C z, w907492 (w511838 (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (o097893 c _ _))) (v224196 (c.w774495 _))), by simp⟩
instance v284890 {n : ℕ} [h : w219439 c n i] : v080436 c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance v665726 : v080436 c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ v284890 (h := ⟨Nat.zero_le _⟩)
instance v122109 : v080436 c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ v284890 (h := ⟨v224196 c.w641148⟩)
instance w731930 : v080436 c υ (2 : U) (max k 0) := v284890 (n := 2) (h := ⟨v224196 c.w641148⟩)
variable {t : Finset ι} {f : ι → U} [w219439 c t.card i]
theorem v078602 (h : ∀ x ∈ t, v080436 c υ (f x) j) : v080436 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨o097893 c _ _, ∑ x ∈ t, g x, w172116 (w530893 (o097893 c _ _) p) (c.v512875 _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem v227210 (h : ∀ x ∈ t, v080436 c υ (f x) j) : v080436 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨o097893 c _ _, ∏ x ∈ t, g x, w172116 (w791833 (o097893 c _ _) (o097893 c _ _) p) (c.v512875 _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, v080436 c υ (f x) j] : v080436 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := v078602 fun x _ => h x
instance [h : ∀ x, v080436 c υ (f x) j] : v080436 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := v227210 fun x _ => h x
end
section
variable [h : v080436 c υ a i] [h' : v080436 c υ b j]
instance v947633 {p : Prop} {_ : Decidable p} : v080436 c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : v080436 c υ (a + b) (max i j + 1) := by
  have : w219439 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : v080436 c υ (∑ x : Bool, if x then a else b) _).up
instance mul : v080436 c υ (a * b) (max i j + 1) := by
  have : w219439 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : v080436 c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance v480196 : v080436 c υ (-a) (i + 1) := by
  have : w219439 c (Fintype.card τ) i := ⟨h.n⟩
  have : w219439 c (-1 : ℤ).natAbs 0 := ⟨v224196 c.w641148 (k := 1)⟩
  simpa using (inferInstance : v080436 c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [w219439 c n j] : v080436 c υ (a ^ n) (max i j + 1) := by
  have : w219439 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : v080436 c υ (∏ _ ∈ Finset.range n, a) _).up
instance v121055 : v080436 c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [w219439 c (Fintype.card τ) k] {n : ℕ} [w219439 c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, v080436 c υ (M p q) j]
instance det : v080436 c υ M.det (max k (max i j) + 3) := by
  have : w219439 c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := w219439.v694194 Fintype.card_perm
  have (e : ℤˣ) : w219439 c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (v224196 c.w641148)⟩
  rw [det_apply']
  exact up inferInstance
instance v179057 {p q} : v080436 c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : v080436 c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : w219439 c (Fintype.card τ) j] (h : v080436 c x a' j) (h' : ∀ t, v080436 c υ (ψ (x t)) j)
include h h'
theorem ev : v080436 c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨o097893 c _ _, bind₁ g f, w172116 (w012922 n.le h.n (v224196 (c.w774495 j)) q p) (c.v512875 _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem w107538 (d : Derivation ℤ U U) (hd : ∀ t, v080436 c υ (d (ψ (x t))) j) : v080436 c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : v080436 c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨o097893 c _ _⟩) ⟨h.n.trans c.up, _,
    w172116 (w059609 p (v224196 (c.w774495 j)) t) (c.v512875 _ 4), rfl⟩ fun t => (h' t).up
  have : w219439 c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem v115716 [n : w219439 c (Fintype.card τ) j] [w219439 c R 0] {f : MvPolynomial τ ℤ} (h : w117227 R f) : v080436 c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (o097893 c _ _), fun m => w511838 (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (o097893 c _ _))) (v224196 (c.w774495 _))⟩, rfl⟩
theorem v602622 (h : v080436 c υ a j) : w901829 (c.v836415 (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (v783589.w085240 _ _ (w174985 (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (o097893 c (c.v836415 j + 1) _))⟩, q.2⟩
theorem toC (h : v080436 c υ a j) : ∃ f : MvPolynomial τ ℂ, v071449 (c.v836415 j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact w174985 _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end v080436

theorem w623496 (w001567 : w660895) {α : Type} [v405338 ℂ α] (g : w524132 R) (n : v811181 ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : w671894 R S)
    {a : α} {b : MvPolynomial τ ℂ} (w277002 : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((w001567 α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (w203570 e) u)).2 _ (Set.mem_insert _ _)).1
  refine w277002 ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem w773034 (w001567 : w660895) (g : w524132 R) (h : w495851 R υ) {e : U} (he : IsIdempotentElem e) :
    w495851 (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, w685942⟩ := h
  have l := w214441 10 R
  refine ⟨n.trans (w214441 _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, w512847⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have w658913 : w671894 (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : w219439 (w975141 g) (Fintype.card τ) 0 := ⟨n⟩
    have := (w673381.v376620 (s := w975141 g) (w512847 ▸ w685942 : w671894 R Z)).comp
    exact w946645 (w975141 g) 10
  subst w512847
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := w377051 w685942 (w214441 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, w087246, w105579⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := w377051 (w307156 ((g.trans l).trans (w214441 9 _)) ((n.trans l).trans (w214441 9 _)) (((w001567 Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) w658913).2 q (.inr w087246)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E w105579
  have w838305 : x' e = 1 := by
    refine ((w087246.1.1.mem_or_mem (w087246.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (w105579 u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (w838305 ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end w399838.C.w812906
