import P.M55388
import P.M69557

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial w285463
open scoped Polynomial.Bivariate

namespace w241768
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

theorem v768555 {p : K[X][Y]} (h : ∀ i j, (p.coeff i).coeff j ∈ R) :
    ∃ q : R[X][Y], q.map (mapRingHom R.subtype) = p := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ?_))
  exact ⟨⟨_, h i j⟩, rfl⟩

theorem v768383 {s : Set L} (x y : gen R s) (p : R[X][Y]) :
    ((aevalAeval x y p : gen R s) : L) = aevalAeval (x : L) (y : L) (p.map (mapRingHom R.subtype)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Subring.coe_add, hp, hq]
  | monomial n a =>
    rw [map_monomial, w367994, w367994, Subring.coe_mul, Subring.coe_pow]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Subring.coe_add, hp, hq]
    | monomial n a => simp [w725641]

theorem w711162 {s : Set L} (t : Set (gen R s)) (h : ∀ x : gen R s, x.1 ∈ s → x ∈ t) : Algebra.adjoin R t = ⊤ := by
  have : gen R s ≤ (Algebra.adjoin R t).toSubring.map (gen R s).subtype := w199476.2
    ⟨fun a ha => ⟨_, (Algebra.adjoin R t).algebraMap_mem ⟨a, ha⟩, rfl⟩,
      fun x hx => ⟨⟨x, w551681 hx⟩, Algebra.subset_adjoin (h _ hx), rfl⟩⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, e⟩ := this x.2
  rwa [← Subtype.ext e]

theorem w247496 {C : Subring L} {x : C} (h : w883243 C x.1) : IsUnit x :=
  .of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.1))

theorem w510790 {s : Set L} {x y : L} (hx : x ∈ gen R s) (hy : y ∈ gen R s) {p : K[X][Y]}
    (h : ∀ i j, (p.coeff i).coeff j ∈ R) : aevalAeval x y p ∈ gen R s := by
  obtain ⟨q, rfl⟩ := v768555 h
  rw [← v768383 ⟨x, hx⟩ ⟨y, hy⟩]
  exact Subtype.property _

theorem v597120 {Q : Fin m → v921748 K L} {c : w289150 K L m} (g : c.w767388 R Q) (hG : ∀ p, c.val p = 0 ↔ c.G ∣ p)
    (ne : c.val (derivative c.G) ≠ 0) : ∃ δ : Derivation R (c.ring R) (c.ring R), w251316 δ ∧ w300133 δ ∧
      ∀ y : c.ring R, y.1 = c.φ → w883243 (c.ring R) ((δ y).1 / c.val (derivative c.G)) := by
  obtain ⟨G, w659517⟩ := v768555 fun i j => (g.coeff i j).1
  obtain ⟨h, w766643⟩ := v768555 fun i j => (g.coeff i j).2
  let x : c.ring R := ⟨c.φ, w551681 (by simp)⟩
  let y : c.ring R := ⟨c.z, w551681 (by simp)⟩
  let w : c.ring R := ⟨(c.val c.h)⁻¹, w551681 (by simp)⟩
  have v : ∀ p : R[X][Y], (aevalAeval x y p).1 = c.val (p.map (mapRingHom R.subtype)) := v768383 x y
  have inj : Function.Injective (mapRingHom R.subtype) := map_injective _ Subtype.val_injective
  obtain ⟨δ, h₁, h₂, h₃⟩ := w953831 x y w G h (fun p => by
      rw [Subtype.ext_iff, v, ← map_dvd_map _ inj (monic_of_injective inj (w659517 ▸ g.monic)), w659517, ← hG]; rfl)
    (Subtype.ext (by rw [Subring.coe_mul, v, w766643]; exact inv_mul_cancel₀ g.ne))
    (w711162 _ (by rintro ⟨_, _⟩ (rfl | rfl | rfl) <;> simp [x, y, w])) (by
      obtain ⟨p, rfl | rfl | rfl, hp⟩ := g.nodal
      · exact ⟨_, .inl rfl, w247496 (by rwa [v, ← w027985, w659517])⟩
      · exact ⟨_, .inr (.inl rfl), w247496 (by rwa [v, ← derivative_map, w659517])⟩
      · refine ⟨_, .inr (.inr rfl), w247496 ?_⟩
        simp only [v, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ← w027985, ← derivative_map, w659517]
        exact hp)
  refine ⟨δ, h₁, h₂, fun y' e => ?_⟩
  rw [show y' = x from Subtype.ext e, h₃, Subring.coe_mul, v, v, ← derivative_map, w659517, w766643, mul_div_cancel_left₀ _ ne]
  exact ⟨g.ne, w766643 ▸ v h ▸ Subtype.property _, w.2⟩

theorem v159485 (P : v921748 K L) (a : K) : P.1 (algebraMap K L a) ≤ 1 := by
  by_cases h : a = 0
  · simp [h]
  · exact (P.2.2 a h).le

theorem w005891 {Q : Fin m → v921748 K L} {c : w289150 K L m} (g : c.w767388 R Q) {j : Fin m} (h : c.w538610 ≠ some j) :
    ¬ ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun H => by
  rcases g.off j h with e | e
  · exact e.not_ge (H _ (w551681 (by simp)))
  · have := H (c.val c.h)⁻¹ (w551681 (by simp))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using g.ne))] at this
    exact e.not_ge this

variable [IsAlgClosed K] [w523590 K L]

theorem v589447 {Q : Fin m → v921748 K L} {c : w289150 K L m} (g : c.w767388 R Q) : ∃ a : c.ring R, a.1 = c.v294300 Q ∧ a ≠ 0 ∧
    Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
      ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1 := by
  rcases e : c.w538610 with _ | j
  · refine ⟨1, by simp [w289150.v294300, e], one_ne_zero, ?_, fun y => iff_of_true (by simp) fun j H => ?_⟩
    · have : Subsingleton (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) := by simp
      have : IsLocalization.Away (0 : R) (c.ring R ⧸ Ideal.span {(1 : c.ring R)}) :=
        .mk _ (isUnit_of_subsingleton _) (fun _ => ⟨0, 0, Subsingleton.elim _ _⟩) fun _ _ _ => ⟨1, by simp⟩
      exact .of_isLocalizationAway (0 : R)
    · exact (w005891 g (by simp [e]) H).elim
  obtain ⟨-, on, hz⟩ := g.point j e
  have w986238 : c.v294300 Q = c.φ - algebraMap K L ((Q j).ev c.φ) := by simp [w289150.v294300, e]
  have all : ∀ z ∈ c.ring R, (Q j).1 z ≤ 1 := fun z hz => (w199476 (C := (Q j).1.valuationSubring.toSubring)).2
    ⟨fun a _ => v159485 _ a, fun y hy => (on y hy).1⟩ hz
  let a : c.ring R := ⟨c.v294300 Q, w986238 ▸ sub_mem (w551681 (by simp)) (w394308 (on _ (by simp)).2)⟩
  have a0 : c.v294300 Q ≠ 0 := fun z => g.tr (by rw [sub_eq_zero.1 (w986238.symm.trans z)]; exact isAlgebraic_algebraMap _)
  have lt : ∀ y ∈ Ideal.span {a}, (Q j).1 y.1 < 1 := fun y hy => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' (all _ b.2)).trans_lt
      ((congrArg (Q j).1 w986238).trans_lt ((Q j).w350113 (on _ (by simp)).1))
  let π := Ideal.Quotient.mk (Ideal.span {a})
  let S : Subring L := ((π.comp (algebraMap R _)).range.comap π).map (c.ring R).subtype
  have mem : ∀ (y : c.ring R) (r : R), (y.1 - algebraMap K L r) / c.v294300 Q ∈ c.ring R → y.1 ∈ S := fun y r h =>
    ⟨y, ⟨r, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2
      ⟨⟨_, h⟩, Subtype.ext (div_mul_cancel₀ _ a0)⟩)).symm⟩, rfl⟩
  have out : ∀ y : c.ring R, y.1 ∈ S → ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := by
    rintro y ⟨y', ⟨r, hr⟩, e⟩
    exact ⟨r, Ideal.Quotient.eq.1 (Subtype.ext e ▸ hr.symm)⟩
  have cs : ∀ r ∈ R, algebraMap K L r ∈ S := fun r hr => mem ⟨_, w394308 hr⟩ ⟨r, hr⟩ (by simp)
  have s₁ : c.φ ∈ S := mem ⟨_, w551681 (by simp)⟩ ⟨_, (on c.φ (by simp)).2⟩ (by simp [← w986238, a0])
  have s₂ : c.z ∈ S := mem ⟨_, w551681 (by simp)⟩ ⟨_, (on c.z (by simp)).2⟩ hz
  have hm : c.val c.h ∈ c.ring R := w510790 (w551681 (by simp)) (w551681 (by simp)) fun i j => (g.coeff i j).2
  have s₃ : (c.val c.h)⁻¹ ∈ S := by
    have hi : (c.val c.h)⁻¹ ∈ c.ring R := w551681 (by simp)
    obtain ⟨r, hr⟩ := out ⟨_, hm⟩ ((w199476 (s := {c.φ, c.z})).2 ⟨cs, by rintro _ (rfl | rfl) <;> assumption⟩
      (w510790 (w551681 (by simp)) (w551681 (by simp)) fun i j => (g.coeff i j).2))
    have e₁ := (Q j).w254328 (all _ hm) (all _ hi)
    rw [mul_inv_cancel₀ g.ne, (Q j).w362701 (a := 1) (by simp), (Q j).w362701 (a := r) (lt _ hr)] at e₁
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hr
    have hb' : b.1 * c.v294300 Q = c.val c.h - algebraMap K L r := congrArg Subtype.val hb
    have e₂ := congrArg (algebraMap K L) e₁
    rw [map_one, map_mul] at e₂
    have hr' := (on (c.val c.h)⁻¹ (by simp)).2
    generalize (Q j).ev (c.val c.h)⁻¹ = r' at e₂ hr'
    refine mem ⟨_, hi⟩ ⟨_, hr'⟩ ?_
    convert neg_mem (mul_mem (mul_mem hi (w394308 hr')) b.2) using 1
    have := g.ne
    field_simp
    linear_combination e₂ + algebraMap K L r' * hb'
  have w020667 : ∀ y : c.ring R, ∃ r : R, y - algebraMap R _ r ∈ Ideal.span {a} := fun y =>
    out y (w199476.2 ⟨cs, by rintro _ (rfl | rfl | rfl) <;> assumption⟩ y.2)
  have zero : ∀ r : R, (Q j).1 (algebraMap K L r) < 1 → r = 0 := fun r h =>
    Subtype.ext (by_contra fun n => h.ne ((Q j).2.2 _ n))
  refine ⟨a, rfl, fun z => a0 (congrArg Subtype.val z), ?_, fun y => ⟨fun hy j' H => ?_, fun H => ?_⟩⟩
  · refine .of_equiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun y => ?_⟩)
    · exact zero r (lt _ (Ideal.Quotient.eq_zero_iff_mem.1 hr))
    · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, hr⟩ := w020667 y
      exact ⟨r, (Ideal.Quotient.eq.2 hr).symm⟩
  · obtain rfl : j = j' := by_contra fun n => w005891 g (by simpa [e] using n) H
    exact lt y hy
  · obtain ⟨r, hr⟩ := w020667 y
    have := (Q j).1.map_sub_lt (H j all) (lt _ hr)
    obtain rfl := zero r (by simpa [w725641] using this)
    simpa using hr

end w241768

theorem w448310 (h : w604960) : w457230 := by
  intro K L _ _ _ _ _ _ m Q R c g
  obtain ⟨h₁, h₂, -⟩ := h.w005433 K L m Q R c g
  exact ⟨w241768.v597120 g h₁ h₂, w241768.v589447 g⟩

end w439130.v240138
