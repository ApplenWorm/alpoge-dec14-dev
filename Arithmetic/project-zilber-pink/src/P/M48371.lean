import P.M70687
import P.M39000

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}

theorem w775305 (γ : w476069.w161820 H A) {S} {y : w295602 n A} (h : ∀ a, -H.wt a ∉ S → (w825663 H.L A *ᵥ y) a = 0) : y ∈ w476069.w617979 H A S := by
  obtain ⟨v, a, b, -⟩ := w476069.w376211 (H := H) S y
  have : w825663 H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact w476069.w392221 b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, w476069.w392221 a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.w825663, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem w780968 (u : IsUnit (w825663 H.L A).det) : ∑ i, ad H.L A ((w825663 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((w825663 H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ w825663 H.L A *ᵥ x = x i := fun i x => by
    rw [L.w198395, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : w825663 H.L A * ∑ i, ad H.L A ((w825663 H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = w825663 H.L A := L.w307637 fun x y => by
    rw [L.w891079, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.w519622, L.w605519 _ x, L.w605519 _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.w519622, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem w658416 (γ : w476069.w161820 H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : w427199 n B} (a : w231902 H Λ h) : ∃ g, w231902 H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : w427199 n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (w433939 a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : w427199 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (w601614.2 a.2 i j z).symm)
  have sg : g ∈ w681938 H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← w600122, ← w600122, ← w045393, e, a.1.2, sub_self]
  have N := w053241 (L.w447472 H.L A) L.w605519 L.v511422 (w780968 γ.w825663) (fun y => by
      rw [← L.w945512, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.w825663, L.w003932, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.w825663])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.w945512] at N
  refine (fun {f : w427199 n A} (N : L.w954675 H.L f) (s : f ∈ w681938 H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, w601614.1 s⟩, e'⟩ : ∃ g, w231902 H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := w476069.w127874 (H := H) (R := A) (S := {H.wt i}) rfl
    refine w476069.w680974 (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (w476069.w257354 (w476069.w294660 sg (w775305 γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (w476069.w680974 (S := {v | v - H.wt i ∈ Λ})
        (w476069.w257354 (w476069.w294660 sg s1 ?_)) sg fun v x w y => ?_) (w476069.w680974 sg (w476069.w257354 s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.w825663, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem w538806 : w686899 p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem w087842 : w686899 p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem w655861 : w686899 p k g g := w538806.2 rfl
theorem w839970 (h : w686899 p k g g') : w686899 p k g' g := w538806.2 (w538806.1 h).symm
theorem w861308 (h : w686899 p k g g') (h' : w686899 p k g' g'') : w686899 p k g g'' := w538806.2 ((w538806.1 h).trans (w538806.1 h'))
theorem w942315 {f f' : w427199 n A} (h : w686899 p k g g') (h' : w686899 p k f f') : w686899 p k (g * f) (g' * f') :=
  w538806.2 (by rw [Matrix.map_mul, Matrix.map_mul, w538806.1 h, w538806.1 h'])
theorem w564936 {j : ℕ} (e : j ≤ k) (h : w686899 p k g g') : w686899 p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem w745825 (h : w686899 p k g g') (f : A →+* B) : w686899 p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem w305214 : w686899 p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem w102750 {f : w427199 n A} (u : IsUnit f.det) (h : w686899 p k (g * f) (g' * f)) : w686899 p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using w942315 h (w655861 (g := f⁻¹))
theorem w391789 (h : w686899 p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using w745825 h f i j)
theorem v840495 (P : w590302 p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  w442963.v750018 P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem w324479 (P : w590302 p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (v511422 P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem w714172 (P : w590302 p A) (h : ∀ j, w231902 H Λ (g.map (mk (span {(p : A) ^ j})))) : w231902 H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (w324479 (k := 0) P (by rw [RingHom.map_det]; exact w433939 (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (v840495 P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [w045393, w600122, w600122, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   w601614.1 fun a b z => v840495 P fun j => w601614.2 (h j).2 a b z⟩
theorem w604658 (γ : w753623 H A) (P : w590302 p A) (a : w231902 H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', w231902 H Λ g' ∧ w686899 p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : w427199 n A // w231902 H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), w686899 p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := w658416 (γ.map (mk _)).tow161820 (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, w538806.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, w686899 p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => w442963.v950826 P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ w564936 (by omega) (w839970 (hs j)) a b
  have ht' : ∀ j, w686899 p j (of t) (s j).1 := fun j => w839970 fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, w686899 p (k + 1) (s j).1 g := Nat.rec w655861 fun j h => w861308 (w564936 (by omega) (hs j)) h
  exact ⟨of t, w714172 P fun j => w538806.1 (ht' j) ▸ w179757 (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    w861308 (ht' (k + 1)) (h0 (k + 1))⟩

theorem w347583 : w448447 := fun _ _ _ σ => let ⟨c, c0, w858857⟩ := σ.w858857
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P w450000 => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w450000.ne'
    exact w604658 (w858857 c le_rfl A (w858303 hp hc (v511422 P))).1 P⟩

end w581521.w556393.w570399
