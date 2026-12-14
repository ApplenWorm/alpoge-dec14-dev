module
public import P.M10593

@[expose] public section

noncomputable section
namespace w387988.w430892.w939290
open MvPolynomial

structure w289150 (S : w192698) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  w821796 : S.ω.w402805 o e
  w611990 : (0 : S.G.v294081 S.E).v753664 e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.v294081 S.E) x y (γ γ' : O.ValueGroup), p.v753664 x → q.v753664 y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).v753664 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace w289150
variable {S : w192698} {O : ValuationSubring S.E} (C : w289150 S O)

def v812463 (Y : S.G.v294081 S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.v753664 y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.v294081 S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.v812463 Y l - C.e l)

def v721114 (Y : S.G.v294081 S.E) : Prop :=
  ∃ y, Y.v753664 y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem w053504 {Y : S.G.v294081 S.E} {y} (hY : Y.v753664 y) (hy : y C.o = 1) : C.v812463 Y = y := by
  have h : ∃ y, Y.v753664 y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold v812463
  rw [dif_pos h]
  obtain ⟨hz, w884877⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.w317189 hY
  have hu1 : u = 1 := by simpa [hu, w884877] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem v721114.w994966 {Y : S.G.v294081 S.E} (h : C.v721114 Y) : Y.v753664 (C.v812463 Y) ∧ C.v812463 Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.w053504 hY hy]
  exact ⟨hY, hy⟩

theorem w061531 (Y : S.G.v294081 S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.v812463 Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem w318877 (Y : S.G.v294081 S.E) : ∃ l, C.size Y = O.valuation (C.v812463 Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.v812463 Y l - C.e l)
  exact ⟨l, hl⟩

theorem v721114.w689032 {Y : S.G.v294081 S.E} (h : C.v721114 Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.w053504 hY hy]
  exact hl l

theorem w485765 {Y : S.G.v294081 S.E} {y} (hY : Y.v753664 y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.v721114 Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.w053504 hY hy]
  exact (C.w061531 Y _).1 le_rfl l

theorem w568914 : C.v812463 0 = C.e := C.w053504 C.w611990 C.w821796.2.1

theorem v247258 : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [w061531, w568914]
  intro l
  simp

theorem v721114.w378058 {Y : S.G.v294081 S.E} (h : C.v721114 Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.w994966
  have he : C.v812463 Y = C.e := by
    funext l
    have hl := (C.w061531 Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.w611990

theorem w932668 {u : S.G.v294081 S.E} (h : S.v154270 O u 0) : C.v721114 u := by
  obtain ⟨x, y, hx, hy, ⟨w538510, o', -, w151711⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.w611990.w317189 hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (w538510 l)
  have w615261 : C.e C.o = 1 := C.w821796.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne w151711
  have w734129 : O.valuation (x C.o - c) < 1 := by simpa [w615261] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le w734129 hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have w759487 : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [w759487, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) w734129

theorem v721114.v246168 {Q : S.G.v294081 S.E} (h : C.v721114 Q) (m : ℕ) : C.v721114 (m • Q) ∧
    ∀ l, O.valuation (C.v812463 (m • Q) l - C.e l - m * (C.v812463 Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, w070215⟩ := h.w994966
  have hs := h.w689032
  have w352298 : ∀ l, O.valuation (C.v812463 Q l - C.e l) ≤ C.size Q := (C.w061531 Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.w568914]
    refine ⟨⟨C.e, C.w611990, C.w821796.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, w008207⟩ := hm.w994966
    have w573381 : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.v812463 (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.v812463 (m • Q) l - C.e l)
          = O.valuation ((C.v812463 (m • Q) l - C.e l - m * (C.v812463 Q l - C.e l)) +
              m * (C.v812463 Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' w573381).trans (w352298 l))
    obtain ⟨z, hz, w884877, w147078⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ w008207 w070215 hs hs hx w352298
    rw [succ_nsmul, C.w053504 hz w884877]
    refine ⟨⟨z, hz, w884877, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.v812463 (m • Q) l - C.v812463 Q l + C.e l) +
              ((C.v812463 (m • Q) l - C.e l) + (C.v812463 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((w147078 l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (w352298 l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.v812463 Q l - C.e l))
          = O.valuation ((z l - C.v812463 (m • Q) l - C.v812463 Q l + C.e l) +
              (C.v812463 (m • Q) l - C.e l - m * (C.v812463 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (w147078 l) (hml l)

theorem v721114.w696467 {Q : S.G.v294081 S.E} (h : C.v721114 Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := w289150.v721114.v246168 C h m
  rw [w061531]
  intro l
  have w352298 := (C.w061531 Q _).1 le_rfl l
  calc O.valuation (C.v812463 (m • Q) l - C.e l)
      = O.valuation ((C.v812463 (m • Q) l - C.e l - m * (C.v812463 Q l - C.e l)) +
          m * (C.v812463 Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) w352298)

end w289150
end w387988.w430892.w939290
