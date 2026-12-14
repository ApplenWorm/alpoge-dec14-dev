import P.M29126
import P.M28151

noncomputable section
namespace w439130.v240138.w163538
open w563048.V Polynomial w285463
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {R : Subring K}

def w518640 (C O : Subring L) : Prop := C ≤ O ∧ ∀ x ∈ O, ∃ s ∈ C, w883243 O s ∧ s * x ∈ C

theorem w518640.mono {C C' O : Subring L} (h : w518640 C O) (le : C ≤ C') (le' : C' ≤ O) : w518640 C' O :=
  ⟨le', fun x hx => let ⟨s, a, b, c⟩ := h.2 x hx; ⟨s, le a, b, le c⟩⟩

theorem v231634 {O : Subring L} {x y : L} (h : w883243 O x) (h' : w883243 O y) : w883243 O (x * y) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv x y ▸ mul_mem h.2.2 h'.2.2⟩

theorem w457840 {O : Subring L} {x : L} (h : w883243 O x) : w883243 O x⁻¹ :=
  ⟨inv_ne_zero h.1, h.2.2, (inv_inv x).symm ▸ h.2.1⟩

theorem w505663 {O O' : Subring L} {x : L} (h : w883243 O x) (le : O ≤ O') : w883243 O' x :=
  ⟨h.1, le h.2.1, le h.2.2⟩

def v425603 (c : w289150 K L m) : w289150 K L 0 := ⟨c.φ, c.z, c.G, c.h, none⟩

theorem w909762 {Q : Fin m → v921748 K L} {c : w289150 K L m} (g : c.w767388 R Q) {R' : Subring K} (le : R ≤ R') :
    (v425603 c).w767388 R' Fin.elim0 :=
  ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨le (g.coeff i j).1, le (g.coeff i j).2⟩, g.ne,
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, w505663 b (w095858 le subset_rfl)⟩, fun j => j.elim0, fun j => j.elim0⟩

theorem v791119 {t : Set L} {O : Subring L} (h : w518640 (gen R t) O) {x y z : L} (le : gen R {x, y, z} ≤ O) :
    ∃ s ∈ gen R t, w883243 O s ∧ ∀ C, gen R t ≤ C → s⁻¹ ∈ C → gen R {x, y, z} ≤ C := by
  obtain ⟨a, a₁, a₂, a₃⟩ := h.2 x (le (w551681 (by simp)))
  obtain ⟨b, b₁, b₂, b₃⟩ := h.2 y (le (w551681 (by simp)))
  obtain ⟨c, c₁, c₂, c₃⟩ := h.2 z (le (w551681 (by simp)))
  refine ⟨a * b * c, mul_mem (mul_mem a₁ b₁) c₁, v231634 (v231634 a₂ b₂) c₂, fun C hC hs =>
    w199476.2 ⟨(w199476.1 hC).1, ?_⟩⟩
  have := a₂.1
  have := b₂.1
  have := c₂.1
  rintro _ (rfl | rfl | rfl)
  · convert mul_mem hs (hC (mul_mem (mul_mem a₃ b₁) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₃) c₁)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp
  · convert mul_mem hs (hC (mul_mem (mul_mem a₁ b₁) c₃)) using 1
    rw [SetLike.mem_coe]; congr! 1; field_simp

theorem w237097 {C : Subring L} {a x x' y p p' G G' : L} (ne : p' ≠ 0) (ha : a ∈ C) (k : a * y = x')
    (cr : x * p' = y * p) (v : w883243 C (x / G)) (v' : w883243 C (x' / G')) : p / G / (p' / G') ∈ C := by
  subst k
  convert mul_mem (mul_mem v.2.1 ha) v'.2.2 using 1
  obtain ⟨n₁, n₂⟩ := div_ne_zero_iff.1 v.1
  obtain ⟨n₃, n₄⟩ := div_ne_zero_iff.1 v'.1
  obtain ⟨w337845, w294147⟩ := mul_ne_zero_iff.1 n₃
  field_simp
  linear_combination -cr

theorem w744318 {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] (f : B' ≃+* B)
    (hf : ∀ a, f (algebraMap A B' a) = algebraMap A B a) {δ : Derivation A B B} {δ' : Derivation A B' B'}
    (h₁ : w251316 δ) (h₁' : w251316 δ') (h₂' : w300133 δ') : ∃ a, ∀ x, f (δ' x) = a * δ (f x) := by
  obtain ⟨δ'', w240838, -, k⟩ := v412612 (RingEquiv.refl A) f hf h₁' h₂'
  obtain ⟨a, rfl⟩ := (v861911.w067306.w876370 A B).2 δ δ'' h₁ w240838
  exact ⟨a, fun x => (k x).symm⟩

theorem w886456 {s : Set L} {δ : Derivation R (gen R s) (gen R s)} (h₁ : w251316 δ) (d : Derivation K L L)
    (x y : gen R s) : (δ x).1 * d y.1 = (δ y).1 * d x.1 :=
  w245497 h₁ d (gen R s).subtype (fun a => d.map_algebraMap a.1) x y

theorem w867373 {C C' : Subring L} (e : C = C') : ∃ f : C ≃+* C', ∀ x, (f x).1 = x.1 := by
  subst e
  exact ⟨.refl _, fun _ => rfl⟩

theorem v075329 {s t : Set L} (e : gen R t = gen R s) {δ : Derivation R (gen R s) (gen R s)}
    {δ' : Derivation R (gen R t) (gen R t)} (h₁ : w251316 δ) (h₁' : w251316 δ') (h₂' : w300133 δ')
    (d : Derivation K L L) (x : gen R s) (x' : gen R t) :
    ∃ a ∈ gen R s, ∃ y, a * y = (δ' x').1 ∧ (δ x).1 * d x'.1 = y * d x.1 := by
  obtain ⟨f, hf⟩ := w867373 e
  obtain ⟨a, ha⟩ := w744318 f (fun a => Subtype.ext ((hf _).trans
    ((w725641 a).trans (w725641 a).symm))) h₁ h₁' h₂'
  refine ⟨a, a.2, δ (f x'), ?_, ?_⟩
  · rw [← hf (δ' x'), ha, Subring.coe_mul]
  · rw [← hf x']
    exact w886456 h₁ d x (f x')

variable [IsAlgClosed K] [CharZero K] [w523590 K L]

theorem v092244 (free : w819056) {c : w289150 K L 0} (g : c.w767388 R Fin.elim0) {s : L} (hs : s ∈ c.ring R) (ne : s ≠ 0) :
    ∃ c' : w289150 K L 0, c'.w767388 R Fin.elim0 ∧ c'.φ = c.φ ∧ c'.val (derivative c'.G) = c.val (derivative c.G) ∧
      ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := by
  obtain ⟨-, -, h₁, h₂, -⟩ := free K L 0 _ R c g
  obtain ⟨n, hn⟩ := (h₂ s).1 hs
  obtain ⟨p, -, hp, e⟩ := (h₁ _).1 hn
  let c' : w289150 K L 0 := { c with h := c.h * p }
  have v : c'.val c'.h = c.val c.h * (c.val c.h ^ n * s) := by rw [← e]; exact map_mul (aevalAeval c.φ c.z) _ _
  have h0 := g.ne
  have key : ∀ C, c'.ring R ≤ C ↔ c.ring R ≤ C ∧ s⁻¹ ∈ C := fun C => by
    refine ⟨fun le => ?_, fun ⟨le, hi⟩ => w199476.2 ⟨(w199476.1 le).1, ?_⟩⟩
    · have le' : gen R {c.φ, c.z} ≤ C := (w095858 le_rfl (by rintro _ (rfl | rfl) <;> simp [c'])).trans le
      have a : (c.val c.h * (c.val c.h ^ n * s))⁻¹ ∈ C := v ▸ le (w551681 (by simp))
      have b : c.val c.h ∈ C :=
        le' (w241768.w510790 (w551681 (by simp)) (w551681 (by simp)) fun i j => (g.coeff i j).2)
      refine ⟨w199476.2 ⟨(w199476.1 le).1, ?_⟩, ?_⟩
      · rintro _ (rfl | rfl | rfl)
        · exact le' (w551681 (by simp))
        · exact le' (w551681 (by simp))
        · convert mul_mem a (le' hn) using 1
          rw [SetLike.mem_coe]; congr! 1; field_simp
      · convert mul_mem a (pow_mem b (n + 1)) using 1
        field_simp
        ring
    · rintro _ (rfl | rfl | rfl)
      · exact le (w551681 (by simp [c']))
      · exact le (w551681 (by simp [c']))
      · have a : (c.val c.h)⁻¹ ∈ C := le (w551681 (by simp))
        rw [v, mul_inv, mul_inv, ← inv_pow]
        exact mul_mem a (mul_mem (pow_mem a n) hi)
  refine ⟨c', ⟨g.tr, g.monic, g.degree, g.root, g.top, fun i j => ⟨(g.coeff i j).1, ?_⟩, by rw [v]; simp [h0, ne],
    let ⟨p, a, b⟩ := g.nodal; ⟨p, a, w505663 b ((key _).1 le_rfl).1⟩, fun j => j.elim0, fun j => j.elim0⟩,
    rfl, rfl, key⟩
  simp only [c', coeff_mul, finsetSum_coeff]
  exact sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (g.coeff _ _).2 (hp _ _)

theorem w118672 (ring : w457230) {c c' : w289150 K L 0} (g : c.w767388 R Fin.elim0) (g' : c'.w767388 R Fin.elim0)
    (e : c'.ring R = c.ring R) (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ c.ring R := by
  obtain ⟨⟨δ, h₁, -, u⟩, -⟩ := ring K L 0 _ R c g
  obtain ⟨⟨δ', h₁', h₂', u'⟩, -⟩ := ring K L 0 _ R c' g'
  obtain ⟨a, ha, y, k, cr⟩ := v075329 e h₁ h₁' h₂' d ⟨c.φ, w551681 (.inl rfl)⟩ ⟨c'.φ, w551681 (.inl rfl)⟩
  exact w237097 ne ha k cr (u _ rfl) (w505663 (u' _ rfl) e.le)

theorem v746408 (free : w819056) (ring : w457230) {Q : Fin m → v921748 K L} {c c' : w289150 K L m} {R' : Subring K}
    (g : c.w767388 R Q) (g' : c'.w767388 R' Q) {O : Subring L} (l : w518640 (c.ring R) O) (l' : w518640 (c'.ring R') O)
    (d : Derivation K L L) (ne : d c'.φ ≠ 0) :
    d c.φ / c.val (derivative c.G) / (d c'.φ / c'.val (derivative c'.G)) ∈ O := by
  let S := O.comap (algebraMap K L)
  have le : R ≤ S := (w199476.1 l.1).1
  have le' : R' ≤ S := (w199476.1 l'.1).1
  have p : w518640 ((v425603 c).ring S) O := l.mono (w095858 le subset_rfl) (w199476.2 ⟨fun _ a => a, (w199476.1 l.1).2⟩)
  have p' : w518640 ((v425603 c').ring S) O :=
    l'.mono (w095858 le' subset_rfl) (w199476.2 ⟨fun _ a => a, (w199476.1 l'.1).2⟩)
  obtain ⟨s, s₁, s₂, s₃⟩ := v791119 p p'.1
  obtain ⟨c₁, g₁, a₁, b₁, k₁⟩ := v092244 free (w909762 g le) s₁ s₂.1
  have o₁ := (k₁ O).2 ⟨p.1, s₂.2.2⟩
  have i₁ := s₃ _ ((k₁ _).1 le_rfl).1 ((k₁ _).1 le_rfl).2
  obtain ⟨t, t₁, t₂, t₃⟩ := v791119 p' o₁
  obtain ⟨c₂, g₂, a₂, b₂, k₂⟩ := v092244 free g₁ (i₁ t₁) t₂.1
  obtain ⟨c₃, g₃, a₃, b₃, k₃⟩ := v092244 free (w909762 g' le') t₁ t₂.1
  have e₂ := (k₂ _).1 le_rfl
  have e₃ := (k₃ _).1 le_rfl
  have := w118672 ring g₂ g₃ (le_antisymm ((k₃ _).2 ⟨i₁.trans e₂.1, e₂.2⟩) ((k₂ _).2 ⟨t₃ _ e₃.1 e₃.2, e₃.2⟩)) d
    (a₃ ▸ ne)
  rw [a₃, b₃, a₂, b₂, a₁, b₁] at this
  exact (k₂ O).2 ⟨o₁, t₂.2.2⟩ this

end w439130.v240138.w163538
