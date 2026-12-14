import P.M66543
import P.M78877
import P.M65295
import P.M11057

set_option autoImplicit false
noncomputable section
namespace w399838.M.w404568
open Polynomial w399838.K w060607 w581521 w581521.w397618 w581521.w397618.w534253.w558391 w581521.w243304
open w581521.w397618.w534253 hiding X ext
open w581521.v132643.B (w192080)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def w165243 : A[X] := ∑ i, monomial (e i) (v i)
theorem w598083 (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (w165243 e v).map φ = C s * w165243 e u := by
  simp only [w165243, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem w297078 (i : κ) : (w165243 e v).coeff (e i) = v i := by classical simp [w165243, coeff_monomial, k.eq_iff]
theorem w265357 {v : κ → A} (h : ∃ i, v i ≠ 0) : w165243 e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← w297078 v k i, z, coeff_zero])
end
variable {T T' : w534253} (m : T.w558391) (m' : T'.w558391) (L : w779333 T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem w256770 (g : v893965 ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.v593690 j f := by
  have : T'.w868153 f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((w075451 f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := w279595 f j
  rwa [this, coeff_monomial_same] at k
theorem w454046 (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * w594299 m (L.l x) i := ((L.ev.2 a 1 _ (m.w617143 i)).2 x).trans (by rw [pow_one]; rfl)
theorem v489123 (a i) : T'.v593690 L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.w617143 i)).1
def v195999 : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = w594299 m' x ∧ (w165243 e (w594299 m (L.l x))).eval (v (.inr ())) = 0}
def w430843 : MvPolynomial (m'.κ ⊕ Unit) w340002 →ₐ[w340002] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem w283192 (g x) : (w430843 m' g).map (T'.ev x : T'.R →+* ℂ) = v424036 (w594299 m' x) (g.map (algebraMap w340002 ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem w423251 {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (v195999 m m' L e) ↔ ∀ x t, (w165243 e (w594299 m (L.l x))).eval t = 0 → (v424036 (w594299 m' x) g).eval t = 0 :=
  ⟨fun h x t q => (w624166 _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [w624166, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem w860011 {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.v062926 m'.Γ) : ∃ f, w430843 m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, w430843, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := w340002)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem w720762 (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (v195999 m m' L e), v424036 (w594299 m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = w165243 Fin.val (L.s · x) * w165243 e (w594299 m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * w165243 e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, w165243, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, w598083 _ _ (T'.ev x : T'.R →+* ℂ) (w454046 m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := w860011 m' fx
  replace z : ∀ x, v424036 (w594299 m' x) (f.map (algebraMap w340002 ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← w283192, z, Polynomial.map_prod]
  refine ⟨_, (w423251 m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (w001073 (γ j).1 y), q]
    exact mul_ne_zero (w265357 Fin.val_injective (L.w511153 _)) (w265357 k (m.w096560 _))
theorem w511153 (g : v893965 ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : w857491^[8] (w857491^[8] (w857491^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (v195999 m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (v195999 m m' L e) | v071449 R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.v593690 ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * w594299 m (L.l ξ) i ∧
      v869863 D (w594299 m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, w207706⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (v195999 m m' L e) | v071449 R f}, v424036 (w594299 m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := w720762 m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (v424036 (w594299 m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, w042049, w182631⟩ := v804236 f2 w207706
  obtain ⟨⟨j, w271445⟩, a, a0⟩ := And.intro (m'.w096560 y) (L.w511153 ξ)
  have w846178 : ∀ (s : ℂˣ) x, w594299 m' (s • x) = s.1 • w594299 m' x := fun s x => funext (w395293 s x)
  have pm := fun a x => w598083 e _ (T'.ev x : T'.R →+* ℂ) (w454046 m L a · x)
  have w603763 := fun a (s : ℂˣ) => (w598083 e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => w192080 (v489123 m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (w598083 e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (w265357 k (m.w096560 _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have w979360 := w172116 (w585800 ((c'.trans (w180749 8 _)).trans (w180749 8 _)) (w234773 (c'.trans (w180749 8 _)) (w585800 c' (w913296 (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (w172116 p1 ((Nat.le_add_right R 2).trans (w180749 8 _))) ((Nat.le_add_left 2 R).trans (w180749 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (w180749 8 _)).trans (w180749 8 _))) d
  obtain ⟨G, w659517⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := w979360.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have w656176 : ∀ x, (w430843 m' G).map (T'.ev x : T'.R →+* ℂ) = (C (w594299 m' x j) ^ (R + 1 - δ) * v424036 (w594299 m' x) f) ^ n := fun x => by
    rw [w283192, w659517]; simp [v424036]
  rw [← w659517] at w979360
  have w269440 := w199465 P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (w594299 m' ξ j) ^ (R + 1 - δ) * v424036 (w594299 m' ξ) f) fun t z => by
      rw [eval_mul, w182631 _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, w277002⟩ := L.w511153 (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (w603763 b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left w277002] at this
      exact (congrArg (fun u => (v424036 u _).eval t) (w846178 (.mk0 s s0) ξ)).symm.trans ((w423251 m m' L e).1 f1 _ t this)
  rw [← w656176] at w269440
  choose H w239445 using fun i => w190780 T'.Ω g w269440 (e i)
  simp only [w297078 _ k] at w239445
  obtain ⟨h, w269440⟩ := w269440
  have w883187 := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (w239445 i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((w883187 i ξ).trans ((congrArg _ w269440).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have w207723 := (w656176 y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 w271445)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show w430843 m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := w165243 e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← w239445]
      simp only [w165243, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at w207723
    exact w207723 (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨w256770 g fun s => ?_, by rw [hx, w454046]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((w603763 a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [w883187, w603763, mul_mul_mul_comm, w883187, w656176, w656176, w846178, w042049, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, w192080 (v489123 m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := w809174 w979360 ((w283192 m' G ξ).symm.trans_ne (w269440.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (w269440.symm.trans (w283192 m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (w180749 8 _)).trans (w180749 8 _)).trans (w180749 8 _)).trans d)) h0
    rwa [coeff_map, w297078 _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : v893965 ξ) {N b : ℕ} (w277002 : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.v593690 b (W a i) ∧ T'.ev ξ (W a i) = s * w594299 m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : w779333 T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.w096560 (L.l y)
  choose α a0 using L.w511153
  let Λ (a) : T.R →ₐ[w340002] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.w868153
  have ev : ∀ a j f, T.v593690 j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (w929262 d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have w337609 : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.w617143 i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.v593690 j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, w454046, (h a i).2, (L.ev.2 u j f d).2]; ring
  have w579066 : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, w454046]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have w208323 : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.w349825 (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (w337609 a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.w779923 f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.w159352 (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => w208323 ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := w269095.w463480 (.id _) p (fun z => w579066 ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (w579066 ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[w340002] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => w208323 _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have w445233 : ∀ a j f, T.v593690 j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / w594299 m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (w579066 y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, w454046, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := w594299 m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have w652651 := fun a i => g ((el a _).trans (w337609 a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨w277002, fun a j f d => ⟨w256770 g fun t => mul_left_cancel₀ ((w192080 (w524589 (v489123 m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (w579066 ξ j))) ?_, w445233 a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (w652651 a i).symm⟩⟩
  · rw [id a j f d, w192080 (w288762 (w524589 (h a _).1 j) (L.ev.2 _ j f d).1), w192080 (w524589 (v489123 m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← w652651, w445233 a 1 _ (m.w617143 i), z, pow_one, zero_mul]
end w399838.M.w404568
