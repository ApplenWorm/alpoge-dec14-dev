module
public import P.M30303
public import P.M20649
public import P.M52815

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.V.w618655
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

theorem w189896.w776169.w830760 {s : w119141} {φ A : Type} [CommRing A] {t : w189896 s φ A}
    {c : w972627 s φ} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} (h : t.w776169 c) (hs : s.w841495 (G^[i] b))
    (hc : c.w841495 (G^[i] b)) (w795580 : t.w841495 (w900740 A) (G^[i] b)) :
    w105708 (G^[i + 20] b) (t.v135461 c) (t.v490912 c) := by
  classical
  set K₀ := Fintype.card (w852238 s.σ.g) * s.w252263 with hK₀
  obtain ⟨D, hD, hDf⟩ := w950109.w776169.w563124 hG h.base h.classes w795580.classes
  have hk : s.σ.w095456 + c.A + 13 + D * (3 + K₀) ≤ G^[i + 20] b := by
    have hF : Fintype.card (w852238 s.σ.g) ≤ G^[i + 11] b :=
      Fintype.card_eq_nat_card.trans_le (w611590 hG hs.model.w236986)
    have hT : s.w252263 ≤ G^[i + 11] b := hG.up (hs.w880978 hG) (by omega)
    have hK : K₀ ≤ G^[i + 12] b := hG.v904578 hF hT
    have h3 : 3 + K₀ ≤ G^[i + 13] b := hG.v707039 (hG.v764192 (i := i + 10) (by norm_num)) hK
    have w730030 : D * (3 + K₀) ≤ G^[i + 14] b := hG.v904578 (hG.up hD (by omega)) h3
    have hP : s.σ.w095456 ≤ G^[i + 14] b := hG.up (hs.model.w292778 hG) (by omega)
    have hA : c.A ≤ G^[i + 14] b := hG.up hc.w049599 (by omega)
    have h₁ : s.σ.w095456 + c.A ≤ G^[i + 15] b := hG.v707039 hP hA
    have h₂ : s.σ.w095456 + c.A + 13 ≤ G^[i + 16] b :=
      hG.v707039 h₁ (hG.v764192 (i := i + 13) (by norm_num))
    have h₃ : s.σ.w095456 + c.A + 13 + D * (3 + K₀) ≤ G^[i + 17] b :=
      hG.v707039 h₂ (hG.up w730030 (by omega))
    exact hG.up h₃ (by omega)
  refine w105708.mono ?_ hk
  rcases isEmpty_or_nonempty φ with hφ | ⟨⟨f₀⟩⟩
  · exact fun p _ _ _ => ⟨1, one_ne_zero, fun f => (IsEmpty.false f).elim⟩
  intro p _ hp x₀
  have hp3 : 3 ≤ p := by omega
  obtain ⟨m, j, hM, hj, hj', hmp⟩ := w116060 (n := 4) (by norm_num) hp3
  have hg := s.σ.two_le
  let w : v413650 s.σ.g := ⟨j, by simp only [Finset.mem_Icc]; omega⟩
  have hC : ∀ x : w281707 p A, Nonempty (w478571 (t.w560990 x.v711957).base.core) := fun x =>
    (h.map x.v711957).base.core.w821605 (w966102 _ (by omega))
  let w632472 : ∀ x : w281707 p A, w478571 (t.w560990 x.v711957).base.core := fun x => (hC x).some
  have hf : ∀ x : w281707 p A, w943667 (w080701.w702044 p) (w632472 x).ξ 4 ≤
      Submodule.span (w080701.w702044 p) (Set.range ((t.w560990 x.v711957).w389630 (w632472 x))) :=
    fun x =>
    (h.map x.v711957).base.w617933 (w632472 x) (v413650.v715385 s.σ.g s.σ.two_le)
  have hα : ∀ x : w281707 p A, ∀ f, w632560 (w080701.w702044 p) (w632472 x).ξ ((t.w560990 x.v711957).w389630 (w632472 x))
      (fun a => if a = c.pivot then 1 else 0) ((t.w560990 x.v711957).w938631 c (w632472 x) f) := fun x f =>
    (h.map x.v711957).w007218 (w632472 x) f
  have hη : w943667 (w080701.w702044 p) (w632472 x₀).ξ j ≤ Submodule.span (w080701.w702044 p)
      (Set.range fun a => (t.w560990 x₀.v711957).base.w056143 (w632472 x₀) ⟨w, a⟩) :=
    (h.map x₀.v711957).base.w617933 (w632472 x₀) w
  have w755944 := (t.w560990 x₀.v711957).base.w778985 (w632472 x₀) ⟨v413650.v715385 s.σ.g s.σ.two_le, c.pivot⟩
  have hδ : (if c.pivot = c.pivot then (1 : w080701.w702044 p) else 0) ≠ 0 := by simp
  obtain ⟨τ, a, w713276⟩ := w632560.w171988
    ((t.w560990 x₀.v711957).base.w605801 (w632472 x₀))
    ((t.w560990 x₀.v711957).base.w508246 (w632472 x₀)) (n := 4) (m := m) (j := j) (by norm_num) hj hM (hf x₀)
    hη (hα x₀ f₀) w755944 hδ
  let Φ : w499213 p A := fun x => w081683 (w080701.w702044 p) (w632472 x).ξ
    (((∏ n, (t.w560990 x.v711957).w389630 (w632472 x) (τ n)) *
      (t.w560990 x.v711957).base.w056143 (w632472 x) ⟨w, a⟩) • (t.w560990 x.v711957).w938631 c (w632472 x) f₀ ^ p)
  refine ⟨Φ, w713276, fun f => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, 8 * p = 8 * m + c.A + p + r := ⟨8 * p - (8 * m + c.A + p), by omega⟩
  choose Q w996371 hQ using fun l => hDf p f (c.line f l) (c.w138903 f l) (c.w613665 p f l τ ⟨w, a⟩)
  have w512847 : t.classes.v135461 c.tow405116 t.base f ⊆ t.v135461 c f := fun z hz =>
    Set.mem_union_left _ (Set.mem_union_left _ hz)
  have w378092 : ∀ z ∈ t.v135461 c f, v545052 p z ∈ w714333 p (t.v135461 c f) 1 := fun z hz => w952718 hz
  have hcoeff : ∀ l, (Q l).coeff (p * (c.index f l + 1) - 1) ∈
      w714333 p (t.v135461 c f) (D * (m + 1 + p + p * K₀ + 1)) := by
    intro l
    have hle : D * (∑ i, c.w613665 p f l τ ⟨w, a⟩ i + 1) ≤ D * (m + 1 + p + p * K₀ + 1) :=
      Nat.mul_le_mul_left D (by have := c.w006093 p f l τ ⟨w, a⟩; rw [← hK₀] at this; omega)
    by_cases hi : p * (c.index f l + 1) - 1 ≤ D * (∑ i, c.w613665 p f l τ ⟨w, a⟩ i + 1)
    · exact w251555 w512847 (by omega) (((w996371 l) _).1 hi)
    · rw [((w996371 l) _).2 (by omega)]
      exact Submodule.zero_mem _
  refine ⟨v545052 p (t.base.w389306 ^ c.ε f) ^ r * (∏ n, v545052 p (t.θ f (τ n))) *
      ∑ l, v545052 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1), ?_, ?_⟩
  · have h1 : v545052 p (t.base.w389306 ^ c.ε f) ^ r ∈ w714333 p (t.v135461 c f) (r * 1) :=
      w115614 (w378092 _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_insert _ _)))) r
    have h2 : ∏ n, v545052 p (t.θ f (τ n)) ∈ w714333 p (t.v135461 c f) (∑ _n : Fin m, 1) :=
      w373918 _ fun n _ => w378092 _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨τ n, rfl⟩))
    have h3 : ∑ l, v545052 p (t.M f l) ^ p * (Q l).coeff (p * (c.index f l + 1) - 1) ∈
        w714333 p (t.v135461 c f) (p * 1 + D * (m + 1 + p + p * K₀ + 1)) :=
      Submodule.sum_mem _ fun l _ =>
        w346921 (w115614 (w378092 _ (Set.mem_union_right _ ⟨l, rfl⟩)) p) (hcoeff l)
    refine w251555 subset_rfl ?_ (w346921 (w346921 h1 h2) h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hN : D * (m + 1 + p + p * K₀ + 1) ≤ D * (3 + K₀) * p := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left D (by nlinarith)
    nlinarith
  · funext x
    have hx := (t.w560990 x.v711957).base.w605801 (w632472 x)
    have hmono := w961038 (k := w080701.w702044 p) (x := (w632472 x).ξ) (n := 4) (j := j)
      (f := fun n => (t.w560990 x.v711957).w389630 (w632472 x) (τ n))
      (fun n => (t.w560990 x.v711957).base.w778985 (w632472 x) ⟨v413650.v715385 s.σ.g s.σ.two_le, τ n⟩)
      ((t.w560990 x.v711957).base.w778985 (w632472 x) ⟨w, a⟩)
    have h4 : 4 * m + j + p = p * 4 + 1 := hM
    have w098827 : (t.w560990 x.v711957).v490912 c f = x.v711957 (t.v490912 c f) := by
      simp only [w189896.v490912, w189896.w560990, w201712.w560990, map_mul, map_pow]
    change w081683 _ _ _ = _
    rw [w632560.w479618 hx h4 (hf x) (hα x f₀) (hα x f) hmono,
      (h.map x.v711957).w509505 (w632472 x) f τ ⟨w, a⟩ (show 6 ≤ j by omega) (show j ≤ 9 by omega)
        (show 4 * m + j + p = p * 4 + 1 from hM) hr (fun l => hQ l x (w632472 x)), w098827]
    have hL : ∀ z, v545052 p z x = x.v711957 z := fun _ => rfl
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, Finset.sum_apply, coeff_map, Pi.evalRingHom_apply, hL,
      map_pow]
    rfl


end w439130.w250134
