import P.M78877
import P.M89294
import P.M77392
import P.M12260

set_option autoImplicit false
noncomputable section
namespace w399838.M.w321247
open w581521 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w858269 w581521.w934757 MvPolynomial Set Function w399838.K w060607
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem w620623 {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem w083519 (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, v071449 b (g l) ∧ p (g l)) ∧ Ideal.span {P | v071449 b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | v071449 b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : w463224 κ b => monomial (w097175 m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← w063568 (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (w097175 m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : w463224 κ b => monomial (w097175 m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure v364617 : Prop where
  al : ∀ c, w123946 b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, v071449 b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : v364617 O b) (n : card κ ≤ b) (p : ∀ l, v071449 b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem w586492 (l : ν) : aeval z (g l) = 0 := (w191094 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem v364617.v569334 (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((w191094 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem v364617.v957874 {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (w277002 : 1 ≤ b)
    (q : ∀ i l, v071449 b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => w471619.1 (hx l)
  choose c' v using fun i => w471619.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, w191094, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact w907492 (w031921 w277002)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => w471619.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [w586492 e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def v463679 : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def w476996 (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem w267604 {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (v463679 h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (v463679 h) y A.subtype q
theorem w733208 (q : MvPolynomial κ C) : (eval₂Hom (v463679 h) (w476996 h) q).1 = aeval z q := w267604 h _ q
theorem w595371 {q : MvPolynomial κ C} : eval₂Hom (v463679 h) (w476996 h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (w733208 h q ▸ Iff.rfl)
theorem w766262 : Surjective (eval₂Hom (v463679 h) (w476996 h)) := fun f => (w471619.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((w733208 h q).trans u)
theorem w822515 {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (v463679 h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem v066965 {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : v364617 O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (w744003 : w857491^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, v071449 R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (w986238 : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (w160708 : ∀ p, ∃ q, f p = eval₂Hom (v463679 top) (w476996 top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (v463679 cl) (w476996 cl ∘ I))).Etale := by
  have p' := fun l => w172116 (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, v071449 R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ w913296 (by omega) _
  have j₀ : w121925 (v463679 top) (w476996 top) (fun l => map O.subtype (r l)) a₀ := w568636 (I := I) (w766262 top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (w986238.symm.trans (congrArg Subtype.val u))))) w160708
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (w595371 top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((w595371 top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : w121925 (v463679 cl) (w476996 cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, w733208, pderiv_map, w191094] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, w986238]
    obtain ⟨w, w247127, w187560⟩ := o.v957874 n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact w172116 (w419881.w501259 (pr l) r2 i) w744003) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (w247127 l)⟩, fun i => Subtype.ext (.trans ?_ ((w187560 i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, w733208]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := w225675 O d
  have u := j₁.w420516 (B := L) (I := I) (w766262 cl) (Sum.rec (fun l => .inl ((w595371 cl).2 (w586492 e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := w043178 (B := L) (I := I) (w766262 cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (w595371 cl).2 (w586492 e l))) fun q t => o.v569334 n p' e (by omega) ((w595371 cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (v463679 cl) (w476996 cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((w191094 _ _ q).trans
      ((w267604 cl _ q).symm.trans ((congrArg Subtype.val t).trans (w267604 cl _ q')))).trans (w191094 _ _ q').symm)))
  exact @w839382 _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem v014755 (flt : v003300 F) (o : w524132 b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, w976467 b ≤ L → v364617 (w634662 V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.w174985 (algebraMap w340002 ℂ) h
    ⟨(v783589.w085240 b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (w634662 V L).subtype (M i l)).mulVec y i = ∑ l, map (w634662 V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (w634662 V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => w620623 (O := w634662 V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (w634662 V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (w634662 V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : w340002) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin w340002 (range m.z) := (w884758 _ f).trans ⟨w750255, fun u => (w471619.1 u).elim fun P e =>
  (w620623 (O := w634662 ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => w471619.2 ⟨Q, by rw [← w191094, t, e]⟩⟩
def v599770 (T : w534253) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.w220534 V K ≃+* w634662 V K :=
  ((w634662 V K).equivMapOfInjective _ (algebraMap w340002 T.R).injective).symm
theorem w951696 (c : T.w220534 V K) : algebraMap w340002 T.R (v599770 T V K c) = c := congrArg Subtype.val ((v599770 T V K).symm_apply_apply c)
theorem w368920 {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (w634662 V K)} (o : v364617 (w634662 V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (w744003 : w857491^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, v071449 R (map (w634662 V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[w340002] T.R) = Ideal.span (range fun l => map (w634662 V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin w340002 (range m.z)) (I) (a : m.A V K) (l : T.w220534 V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (w986238 : a.1 = f * (m.z (I 0) * m.J I)) (w445233 : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (w634662 V K) (range m.z) := w884758 _
  obtain rfl : y = w476996 cl ∘ I := funext fun b => Subtype.ext (w445233 b)
  have l₀ : T.w220534 ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := w755041 (w223990 m I hf)
  obtain ⟨D, d1, d2, -⟩ := w667821 m I (right_ne_zero_of_mul fun u => h (Subtype.ext (w986238.trans u)))
  have i : AlgebraicIndependent w340002 fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom w340002 T.R T.Ω)
    (w495463 D (fun b => (d1 b).v665726) fun b => (d1 b).v481252 (w707316 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (w750255 ((cl _).1 a.2))⟩ l₀ (w476996 top ∘ I) w986238 (fun _ => rfl) 
    (Localization.Away (⟨a.1, (top _).2 (w750255 ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [w822515 cl l (v599770 T V K).toRingHom w951696, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (v599770 T V K)).bijective) (v066965 o n r2 w744003 rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (w822515 top l₀ ((w634662 ⊤ ⊤).subtype.comp (v599770 T ⊤ ⊤).toRingHom) w951696 _) q⟩) L)
theorem v392561 (G : w265480 F) (w853816 : w273120 F) (flt : v003300 F) (h : w618418 m R) : Ab (F^[3] R) fun _ V => ∀ K, w976467 (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.w220534 V K' ≤ m.A V K'), a.1 = m.v454453 c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.v454453 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.w220534 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.v454453 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have w702372 : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, w513829⟩ := id h
  have o₁ : w524132 (F R) := o.trans (w702372 R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (w702372 R)
  obtain ⟨ν, _, g, c, q, e⟩ := w083519 (b := F R) fun P : MvPolynomial m.κ w340002 => aeval m.z P = 0
  rw [← (w853816 T m R h.1).1] at e
  have : w219439 (w407511 o₁) (card m.κ) 0 := ⟨n⟩
  have : w219439 (w407511 o₁) T.n 0 := ⟨n'.trans (w702372 R)⟩
  have : w219439 (w407511 o₁) (card ν) 2 := ⟨c.trans (o097893 (w407511 o₁) _ _)⟩
  have c1 := (w294069 o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (w294069 o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J w630743 w367541 using w513829
  have H := fun K (u : w976467 (F (F R)) ≤ K) => v014755 flt (o₁.trans (w702372 _)) (w702372 _) p hp t V v K u
  choose g' e' using fun K u l => w620623 fun a => (H K u).al _ (w758391 ((q l).1.2 a) (w702372 _))
  choose J' e'' using fun K u I => w620623 fun a => (H K u).al _ (w758391 ((w630743 I).2 a) ((w702372 _).trans (w702372 _)))
  have E := fun K u c => w368920 (H K u) (n.trans (w702372 _)) r2 ((w461592 o₁).trans (l1 _)) (w702372 _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (w471619.2 ⟨_, w011656 m c⟩)
  have w030712 : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← w191094, e'', w367541]
  have g1 : ∀ K, w976467 (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (w884758 _ _).2 (w471619.2 ⟨_, w030712 K u I⟩)
  have g2 : ∀ K, w976467 (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.v454453 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := w844245 m (w481483 m) (one_mem _) (fun x z => (m.w729444 x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.v454453 c ^ N := by simp only [map_mul, aeval_X, w030712, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, w223984, y2⟩ := (H K u).v957874 (n.trans (w702372 _)) (fun l => (e' K u l).symm ▸ w172116 (q l).1 (w702372 _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (w702372 _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact w172116 (w234773 n (w913296 (by omega) _) (w172116 (w630743 I) (w702372 R)) r2) ((w461592 o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (w471619.2 ⟨monomial c 1, by simp [aeval_monomial, w558391.v454453]⟩) N
    exact ⟨N, fun I => ⟨_, (w884758 _ _).2 (w223984 I)⟩, by simpa only [map_mul, aeval_X, w030712, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => v275329 m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end w399838.M.w321247
