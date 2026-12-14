import P.M20782
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311

namespace w764516
variable {s N d : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem w117370 (O : ValuationSubring K) {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))).1 c

theorem w641148 (O : ValuationSubring K) {F : w572068 s N K} (h : F ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ ∀ β, (C (F.coeff α)⁻¹ * F).coeff β ∈ O := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have z := mem_support_iff.1 m
  refine ⟨α, z, fun β => ?_⟩
  rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 z)), mul_one]
  by_cases b : β ∈ F.support
  · exact e β b
  · simp [notMem_support_iff.1 b]

theorem w199476 {J J' : Type} {G : J → v288669 N A} {G' : J' → v288669 N A}
    (h : Submodule.span A (Set.range G) ≤ Submodule.span A (Set.range G')) : gen G ≤ gen G' :=
  Ideal.span_le.2 fun _ m => Submodule.span_subset_span A (v288669 N A) _ (h (Submodule.subset_span m))

theorem w762357 (k : w519771) (ψ : A →+* B) {I : Ideal (v288669 N B)} (h : v609327 I = I) :
    v609327 (I.comap (map ψ)) = I.comap (map ψ) :=
  le_antisymm (fun f m => Ideal.mem_comap.2 (h.le fun l => (m l).imp fun e p => by
    simpa using Ideal.mem_comap.1 p)) (k N A _).1

theorem w590659 (k : w416430) (ψ : A →+* B) (F : w572068 s N A) : gen (w553143 d (map ψ F)) = (gen (w553143 d F)).map (map ψ) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  have : w553143 d (map ψ F) = map ψ ∘ w553143 d F := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [h, Function.comp_apply, coeff_map, coeff_map, h]
  rw [this, gen, gen, Ideal.map_span, Set.range_comp]

theorem w320400 (k : w416430) (u : A) (F : w572068 s N A) : gen (w553143 d (C u * F)) ≤ gen (w553143 d F) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun β => ?_)
  have : w553143 d (C u * F) β = C u * w553143 d F β := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C_mul, coeff_C_mul, h]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)

theorem w072302 (k : w566127) {F : w572068 s N A} (h : w294144 d F) (u : Aˣ) (g : GL (Fin N) A) :
    w001567 d (C (u : A) * w547636 g.val F) = move g (w001567 d F) := by
  have a : gen (w553143 d (C (u : A) * w547636 g.val F)) = gen (w553143 d (w547636 g.val F)) := le_antisymm (w320400 k.w553143 _ _) (by
    have := w320400 (d := d) k.w553143 (u⁻¹ : Aˣ).val (C (u : A) * w547636 g.val F)
    rwa [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this)
  have b := ((k.w553143 s N d).2 A F h).2.1 g
  have c := k.move N A (gen (w553143 d F)) g
  rw [w001567, w001567, a, le_antisymm (w199476 b.le) (w199476 b.ge), c.2.2.2.2.1, c.2.2.2.1]

theorem lift (O : ValuationSubring K) (g : GL (Fin N) K) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val := by
  have e : ∀ (a b : Matrix (Fin N) (Fin N) O), a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b p =>
    Matrix.map_injective (f := O.subtype) Subtype.val_injective (by
      show (a * b).map O.subtype = (1 : Matrix (Fin N) (Fin N) O).map O.subtype
      rw [Matrix.map_mul, p, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ g.mul_inv, e _ _ g.inv_mul⟩, rfl⟩

theorem v532875 (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (f : v288669 N A) :
    map ψ (subst g f) = subst (g.map ψ) (map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q a b => simp only [subst, map_add] at a b ⊢; rw [a, b]
  | mul_X p i a => simp only [subst, map_mul] at a ⊢; rw [a]; simp

theorem w556423 (k : w582685) (ψ : A →+* B) (g₀ : GL (Fin N) A) (g : GL (Fin N) B) (e : g₀.val.map ψ = g.val)
    (I : Ideal (v288669 N B)) : (move g I).comap (map ψ) = move g₀ (I.comap (map ψ)) := by
  have a : move g₀⁻¹ ((move g I).comap (map ψ)) = I.comap (map ψ) := Ideal.ext fun f => by
    rw [← (k N A _ g₀).2.1, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1, Ideal.mem_comap, Ideal.mem_comap, v532875, e,
      (k N B I g).2.1]
  rw [← a, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1]

end w764516

open w764516 in
theorem w901167 : w566127 → w365129 → v251379 → w183922 := by
  intro k w091073 w884758 s N n d a b K _ O F mu
  have w833695 : ∀ (L : Type) [Field L] (G : w572068 s N L), v609327 (w001567 d G) = w001567 d G := fun L _ G => (k.sat N L _).2.1
  refine ⟨fun z => ⟨?_, fun m => ⟨⟨fun _ => trivial, ?_⟩, ?_⟩⟩, w072302 k mu, fun ⟨⟨p1, α, p2⟩, m⟩ =>
    ⟨⟨⟨p1, α, p2⟩, _, ?_, w091073 N n d a b O _ m fun u f u0 h => ?_, m.canonical⟩, fun u g u1 h => ?_, fun L _ _ O' e => ?_⟩⟩
  · obtain ⟨α, q, r⟩ := w641148 O z
    exact ⟨Units.mk0 _ (inv_ne_zero q), r, α, by rw [Units.val_mk0, coeff_C_mul, inv_mul_cancel₀ q, map_one]⟩
  · obtain ⟨α, q, -⟩ := w641148 O z
    exact ⟨α, (w117370 ⊤).2 ⟨q, trivial, trivial⟩⟩
  · let ψ : K →+* (⊤ : ValuationSubring K) := (RingHom.id K).codRestrict _ fun _ => trivial
    have e : (w001567 d F).map (map ψ) = (w001567 d F).comap (map (⊤ : ValuationSubring K).subtype) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun f q => by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_map, show (⊤ : ValuationSubring K).subtype.comp ψ = RingHom.id K from rfl, map_id]
        exact q) fun f q => by
          have := Ideal.mem_map_of_mem (map ψ) (Ideal.mem_comap.1 q)
          rwa [map_map, show ψ.comp (⊤ : ValuationSubring K).subtype = RingHom.id _ from rfl, map_id] at this
    have := ((k.sat N K _).2.2.2.2.2.2 _ ψ).2.2.2.2 n d a b m
    rwa [e, w762357 k.sat _ (w833695 K F)] at this
  · rw [(w884758 N K K O O (RingHom.id O) _ fun _ => rfl).1, w833695]
  · rw [Ideal.mem_comap, map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 h
  · obtain ⟨u0, w780697, -⟩ := (w117370 O).1 u1
    obtain ⟨g₀, e⟩ := lift O g h
    have it := fun G : w572068 s N K => (k.w547636 s N K G).2.2.2.2.2.2.2.2.1 O.toSubring
    have w601501 : ∀ c, w547636 (g⁻¹).val (C c * (C u * w547636 g.val F)) = C (c * u) * F := fun c => by
      rw [← mul_assoc, ← C_mul, (k.w547636 s N K _).2.2.1, (k.w547636 s N K _).2.1, Units.mul_inv, (k.w547636 s N K _).1]
    have w674330 : ∀ β, (C u * w547636 g.val F).coeff β ∈ O := fun β => by
      rw [coeff_C_mul]
      exact mul_mem w780697 (it F g.val p1 (fun i j => (h i j).1) β)
    refine ⟨⟨w674330, ?_⟩, ?_⟩
    · obtain ⟨β, q, r⟩ := w641148 O (F := C u * w547636 g.val F) fun z => by
        have := w601501 1
        rw [z, mul_zero, w547636, map_zero, one_mul] at this
        refine ((w117370 O).1 p2).1 ?_
        rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 u0)]
        simp
      have := it _ (g⁻¹).val r (fun i j => (h i j).2) α
      rw [w601501, coeff_C_mul] at this
      replace this := (O.valuation_le_one_iff _).2 this
      rw [map_mul, map_mul, u1, p2, mul_one, mul_one] at this
      exact ⟨β, (w117370 O).2 ⟨q, w674330 β, (O.valuation_le_one_iff _).1 this⟩⟩
    · have := w072302 k mu (Units.mk0 u u0) g
      rw [Units.val_mk0] at this
      rw [this, w556423 k.move _ g₀ g e]
      exact (k.w298628 N n a b O _ g₀).2 d m
  · have up : ∀ x ∈ O, algebraMap K L x ∈ O' := fun x q => ValuationSubring.mem_comap.1 (e.ge q)
    obtain ⟨w087246, w105579, w358612⟩ := (w117370 O).1 p2
    refine ⟨⟨fun β => by rw [coeff_map]; exact up _ (p1 β), α, ?_⟩, ?_⟩
    · rw [coeff_map]
      exact (w117370 O').2 ⟨(map_ne_zero _).2 w087246, up _ w105579, by rw [← map_inv₀]; exact up _ w358612⟩
    · let f : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => up _ x.2
      have e1 : w001567 d (map (algebraMap K L) F) = (w001567 d F).map (map (algebraMap K L)) := by
        rw [w001567, w001567, w590659 k.w553143, (k.field N K L _).2.1]
      have := ((k.sat N O _).2.2.2.2.2.2 _ f).2.2.2.2 n d a b m
      rwa [← (w884758 N K L O O' f _ fun _ => rfl).2, ← e1, w762357 k.sat _ (w833695 L _)] at this

end w675311
