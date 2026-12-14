module
public import P.M37818

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace w883580.Field
namespace w275264

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def w851589 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : w778835 D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (w136914 b x), w847494 Ω x)

def w351540 (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def w987505 (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def v394629 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  w987505 b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (w987505 b Ω r.2))

def w936599 {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def w800434 {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def w963097 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : w778835 D q) : 𝓞 L :=
  w351540 π (w136914 b x - v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω x))

namespace w603776

theorem w531256 {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : w351540 π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold w351540
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem w162194 (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem w493328 {w962158 : ℕ} [NeZero w962158] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (w573381 : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < w962158) : w136914 b (w909024 b w962158 v) = v := by
  apply b.ext_elem
  intro j
  rw [w577046]
  show (((b.repr v j : ℤ) : ZMod w962158).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (w573381 j).1 (w573381 j).2

theorem w311594 (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (w338965 : ∀ r, w154501 b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (v394629 b 𝔫 rep Ω r) j ∧
      b.repr (v394629 b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (v394629 b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (w987505 b Ω r.2))) j := by
    unfold v394629
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold w987505
    rw [w162194]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (w987505 b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (w987505 b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (w338965 _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (w987505 b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end w603776

theorem w130014 (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (w761613 : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (w338965 : ∀ r, w154501 b (rep r) ≤ t) {Ω : ℕ} (w976298 : 1 ≤ Ω) {q w962158 : ℕ} [NeZero q] [NeZero w962158]
    (x : w778835 D q) (y : w778835 D w962158) (hw : w136914 b (x - w909024 b q (π * w136914 b y)) = w518412 b π x y) :
    w800434 (w851589 b 𝔫 Ω (x - w909024 b q (π * w136914 b y))) = v049779 b π 𝔫 Ω x y ∧
      w936599 (v049779 b π 𝔫 Ω x y) = w851589 b 𝔫 Ω (x - w909024 b q (π * w136914 b y)) ∧
      y + w909024 b w962158 (w963097 b 𝔫 rep Ω π (x - w909024 b q (π * w136914 b y))) =
        w909024 b w962158 (w351540 π (w136914 b x - v394629 b 𝔫 rep Ω (w936599 (v049779 b π 𝔫 Ω x y)))) ∧
      (w957533 b π 𝔫 Ω w962158 t x (v049779 b π 𝔫 Ω x y) →
        w909024 b q (v394629 b 𝔫 rep Ω (w936599 (v049779 b π 𝔫 Ω x y)) +
          π * w136914 b (w909024 b w962158 (w351540 π (w136914 b x - v394629 b 𝔫 rep Ω (w936599 (v049779 b π 𝔫 Ω x y)))))) = x) := by
  set X := x - w909024 b q (π * w136914 b y)
  have w861617 : w136914 b X = w518412 b π x y := hw
  have w532564 : ∀ j, b.repr (w518412 b π x y) j = ((X j).val : ℤ) := fun j => by rw [← w861617, w577046]
  have h1 : w800434 (w851589 b 𝔫 Ω X) = v049779 b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (w518412 b π x y) j / Ω
      rw [w532564 j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (w136914 b X) = Ideal.Quotient.mk 𝔫 (w518412 b π x y)
      rw [w861617]
  have h2 : w936599 (v049779 b π 𝔫 Ω x y) = w851589 b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have w652731 : Ideal.Quotient.mk 𝔫 (v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (w136914 b X) := by
    simp only [v394629, w851589, map_add, hrep]
    abel
  have hdvd : w136914 b X - v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X) ∈ Ideal.span {π} :=
    w761613 (Ideal.Quotient.eq.mp w652731.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : w963097 b 𝔫 rep Ω π X = w := by
    show w351540 π (w136914 b X - v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X)) = w
    rw [hw', w603776.w531256 hπ]
  have hx : w136914 b x - v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X) = π * (w + w136914 b y) := by
    rw [mul_add, ← hw', w861617]
    simp only [w518412]
    ring
  have hx' : v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X) + π * (w + w136914 b y) = w136914 b x := by
    rw [← hx]
    ring
  have hD : w351540 π (w136914 b x - v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X)) = w + w136914 b y := by
    rw [hx, w603776.w531256 hπ]
  have hcell : ∀ j, (Ω : ℤ) * (v049779 b π 𝔫 Ω x y).1 j - t ≤ b.repr (v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X)) j ∧
      b.repr (v394629 b 𝔫 rep Ω (w851589 b 𝔫 Ω X)) j < (Ω : ℤ) * (v049779 b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (v049779 b π 𝔫 Ω x y).1 j = (((w851589 b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (w518412 b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [w532564 j]
      norm_cast
    have hn := w603776.w311594 b 𝔫 w338965 Ω (w851589 b 𝔫 Ω X) j
    have w492681 : (1 : ℤ) ≤ Ω := by exact_mod_cast w976298
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, w575385, w147857, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, w603776.w493328 b _ hmem, hx', w147857]

end w275264
end w883580.Field
