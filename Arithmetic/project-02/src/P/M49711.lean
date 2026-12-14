import P.M85140

noncomputable section

namespace w439130.w902588

open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} {t : Ω}

variable (Ω) in
def w815563.o (V : w815563 F S) (i : S.ι) (P : w877358 L (S.K i)) (a : F) : ℤ :=
  P.v121985 (V.red i (Classical.epsilon (fun c : Ω => V.v i (c • a) = 1) • a))

namespace w398337
variable {b : w267866 L t} {V : w815563 F S} (h : w398337 b.1 V) (hC : w325526) (hR : w476863 L t)
include h

include hR in
theorem w700087 {i : S.ι} {e : Ω} (he : b.1 e = 1) {a : F} (ha : V.v i a ≤ 1) :
    ∃ l : L, l ≠ 0 ∧ b.1 (e - algebraMap L Ω l) < 1 ∧ V.red i (e • a) = algebraMap L (S.K i) l * V.red i a := by
  obtain ⟨l, hl⟩ := hR.residue b e he.le
  refine ⟨l, ?_, hl, ?_⟩
  · rintro rfl
    simp [he] at hl
  · rw [Algebra.smul_def, h.w574632 i _ _ ((h.ext i e).trans he).le ha, h.w692426 (b.v179990 l) hl]

theorem w130503 {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) {a : F} (ha : a ≠ 0) :
    ∃ c : Ω, c ≠ 0 ∧ V.v i (c • a) = 1 := by
  obtain ⟨c, hc⟩ := hg a
  have h0 : b.1 c ≠ 0 := hc ▸ (map_ne_zero _).mpr ha
  exact ⟨c⁻¹, inv_ne_zero ((map_ne_zero _).mp h0), by rw [h.w098248, hc, map_inv₀, inv_mul_cancel₀ h0]⟩

include hC hR

theorem w901277 {i : S.ι} (P : w877358 L (S.K i)) {a : F} {c c' : Ω} (hc : V.v i (c • a) = 1)
    (hc' : V.v i (c' • a) = 1) : P.v121985 (V.red i (c • a)) = P.v121985 (V.red i (c' • a)) := by
  have h0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  have e : c • a = (c / c') • c' • a := by rw [smul_smul, div_mul_cancel₀ _ h0]
  have he : b.1 (c / c') = 1 := by rwa [e, h.w098248, hc', mul_one] at hc
  obtain ⟨l, hl, -, hr⟩ := h.w700087 hR he hc'.le
  rw [e, hr, P.w107207 hC.w633397 hC.w041664 hl]

theorem w134389 {i : S.ι} (P : w877358 L (S.K i)) {a : F} {c : Ω} (hc : V.v i (c • a) = 1) :
    V.o Ω i P a = P.v121985 (V.red i (c • a)) :=
  h.w901277 hC hR P (Classical.epsilon_spec (p := fun c : Ω => V.v i (c • a) = 1) ⟨c, hc⟩) hc

theorem w374573 {i : S.ι} (P : w877358 L (S.K i)) {a : F} (ha : V.v i a = 1) : V.o Ω i P a = P.v121985 (V.red i a) := by
  simpa using h.w134389 hC hR P (c := 1) (by simpa using ha)

theorem w695162 {i : S.ι} (P : w877358 L (S.K i)) {e : Ω} (he : e ≠ 0) : V.o Ω i P (algebraMap Ω F e) = 0 := by
  have e1 : e⁻¹ • algebraMap Ω F e = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ he, map_one]
  rw [h.w134389 hC hR P (c := e⁻¹) (by rw [e1, map_one]), e1, h.w668737, P.v976526 hC.w633397]

variable {i : S.ι} (hg : ∀ f, ∃ c, V.v i f = b.1 c) (P : w877358 L (S.K i))
include hg

theorem w614318 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) : V.o Ω i P (a * a') = V.o Ω i P a + V.o Ω i P a' := by
  obtain ⟨c, -, hc⟩ := h.w130503 hg ha
  obtain ⟨c', -, hc'⟩ := h.w130503 hg ha'
  have e : (c * c') • (a * a') = (c • a) * (c' • a') := by rw [smul_mul_smul_comm]
  rw [h.w134389 hC hR P (c := c * c') (by rw [e, map_mul, hc, hc', mul_one]), h.w134389 hC hR P hc, h.w134389 hC hR P hc', e,
    h.w574632 i _ _ hc.le hc'.le,
    hC.w633397 _ _ P _ _ ((h.w978195 hc.le).mp hc) ((h.w978195 hc'.le).mp hc')]

theorem w105356 {a : F} (ha : a ≠ 0) : V.o Ω i P a⁻¹ = -V.o Ω i P a := by
  have h1 := h.w614318 hC hR hg P ha (inv_ne_zero ha)
  have h2 := h.w695162 hC hR P (one_ne_zero (α := Ω))
  rw [map_one] at h2
  rw [mul_inv_cancel₀ ha, h2] at h1
  omega

theorem w087078 {e : Ω} (he : e ≠ 0) {a : F} (ha : a ≠ 0) : V.o Ω i P (e • a) = V.o Ω i P a := by
  rw [Algebra.smul_def, h.w614318 hC hR hg P ((map_ne_zero _).mpr he) ha, h.w695162 hC hR P he, zero_add]

theorem w597071 {a a' : F} (hlt : V.v i (a' - a) < V.v i a) : V.o Ω i P a' = V.o Ω i P a := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hlt
  obtain ⟨c, hc0, hc⟩ := h.w130503 hg ha
  have h1 : V.v i (c • a' - c • a) < 1 := by
    rw [← smul_sub, ← hc, h.w098248, h.w098248]
    exact mul_lt_mul_of_pos_left hlt (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hc0))
  have h2 : V.v i (c • a') = 1 := by
    rw [← hc]
    exact Valuation.map_eq_of_sub_lt _ (hc ▸ h1)
  rw [h.w134389 hC hR P hc, h.w134389 hC hR P h2, (h.w511416 h2.le hc.le).mpr h1]

end w398337

theorem w690427.w953710 {b : w267866 L t} {M : w289150 Ω F S} (h : w690427 b.1 M) (hC : w325526) (hR : w476863 L t)
    (hg : ∀ i f, ∃ c, M.v i f = b.1 c) (β : S.w931005) {a : F} (ha : a ≠ 0) : M.w361913 β a =
      M.tow815563.o Ω β.1 β.2 a + if β ∈ S.v259673 then M.tow815563.o Ω (S.w224517 β).1 (S.w224517 β).2 a else 0 := by
  obtain ⟨c, -, hc⟩ := h.tow398337.w130503 (hg β.1) ha
  obtain ⟨c', -, hc'⟩ := h.tow398337.w130503 (hg (S.w224517 β).1) ha
  rw [h.tow398337.w134389 hC hR _ hc, h.tow398337.w134389 hC hR _ hc']
  exact h.slope β a c c' hc hc'

def v248950 (p : w877358 Ω F → Prop) (a : F) : ℤ := ∑ᶠ (x) (_ : p x), x.v121985 a

theorem w340256 (p : w877358 Ω F → Prop) (a : F) (s : Finset (w877358 Ω F)) (hs : ∀ x, p x → x.v121985 a ≠ 0 → x ∈ s) :
    v248950 p a = ∑ x ∈ s, if p x then x.v121985 a else 0 := by
  have e : (fun x => ∑ᶠ (_ : p x), x.v121985 a) = fun x => if p x then x.v121985 a else 0 := funext fun x => finsum_eq_if
  unfold v248950
  rw [e]
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  by_cases hp : p x
  · exact hs x hp (by simpa [hp] using hx)
  · simp [hp] at hx

theorem w726318 {p : w877358 Ω F → Prop} {a : F} (h : ∀ x, p x → x.v121985 a = 0) : v248950 p a = 0 := by
  rw [w340256 p a ∅ fun x hp hx => (hx (h x hp)).elim, Finset.sum_empty]

theorem w681236 [w030724 Ω F] (hC : w325526) (p : w877358 Ω F → Prop) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    v248950 p (a * a') = v248950 p a + v248950 p a' := by
  let s := (hC.w907986 Ω F a ha).toFinset ∪ (hC.w907986 Ω F a' ha').toFinset
  have h1 : ∀ x, x.v121985 a ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_left _ (by simpa using hx)
  have h2 : ∀ x, x.v121985 a' ≠ 0 → x ∈ s := fun x hx => Finset.mem_union_right _ (by simpa using hx)
  rw [w340256 p a s fun x _ => h1 x, w340256 p a' s fun x _ => h2 x, w340256 p _ s fun x _ hx => ?_,
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [hC.w633397 _ _ x _ _ ha ha']
    split_ifs <;> simp
  · rw [hC.w633397 _ _ x _ _ ha ha'] at hx
    by_cases h0 : x.v121985 a = 0
    · exact h2 x (by omega)
    · exact h1 x h0

theorem w509462 (φ : F → ℤ) (hφ : ∀ a a', a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a') {e : Ω} (he : e ≠ 0)
    {x u : F} (hx : x ≠ 0) (hu : u ≠ 0) (k : ℤ) (m : Ω →₀ ℤ) (h0 : φ (algebraMap Ω F e) = 0) (h1 : k = 0 ∨ φ x = 0)
    (h2 : φ u = 0) (h3 : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0 ∧ φ (x - algebraMap Ω F ξ) = 0) :
    φ (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u)) = 0 := by
  have one : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  let A : Submonoid F :=
    { carrier := {a | a ≠ 0 ∧ φ a = 0}
      mul_mem' := fun ha ha' => ⟨mul_ne_zero ha.1 ha'.1, by rw [hφ _ _ ha.1 ha'.1, ha.2, ha'.2, add_zero]⟩
      one_mem' := ⟨one_ne_zero, one⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    intro a ha j
    have hi : a⁻¹ ∈ A := ⟨inv_ne_zero ha.1, by
      have := hφ a a⁻¹ ha.1 (inv_ne_zero ha.1)
      rw [mul_inv_cancel₀ ha.1, one, ha.2] at this
      omega⟩
    rcases j with j | j
    · simpa using A.pow_mem ha j
    · simpa [zpow_negSucc, inv_pow] using A.pow_mem hi (j + 1)
  have hk : x ^ k ∈ A := by
    rcases h1 with rfl | h1
    · simpa using A.one_mem
    · exact zp x ⟨hx, h1⟩ k
  rw [Algebra.smul_def]
  exact (A.mul_mem ⟨(map_ne_zero _).mpr he, h0⟩ (A.mul_mem (A.mul_mem hk
    (A.prod_mem fun ξ hξ => zp _ (h3 ξ hξ) _)) ⟨hu, h2⟩)).2

end w439130.w902588
