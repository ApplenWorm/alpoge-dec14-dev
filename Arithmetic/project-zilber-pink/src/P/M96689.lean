import P.M41079

set_option autoImplicit false
namespace w581521.w306800.w969073
open Matrix
variable {F : Type} [Field F] (G : Subgroup (GL (Fin 2) F))
def S (a b c d : F) : Prop := ∃ g ∈ G, g.1 = !![a, b; c, d]
variable {G} {a b c d a' b' c' d' : F}
theorem S.mul (h : S G a b c d) (h' : S G a' b' c' d') :
    S G (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  let ⟨g, m, e⟩ := h
  let ⟨g', m', e'⟩ := h'
  ⟨g * g', G.mul_mem m m', by rw [Units.val_mul, e, e', mul_fin_two]⟩
theorem S.det (h : S G a b c d) : a * d - b * c ≠ 0 := by
  obtain ⟨g, -, e⟩ := h
  have := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [e, det_fin_two_of] at this
  exact this.ne_zero
theorem S.v508012 (h : S G a b c d) (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : S G a' b' c' d' :=
  h1 ▸ h2 ▸ h3 ▸ h4 ▸ h
variable (hD : ∀ s t : F, s ≠ 0 → t ≠ 0 → S G s 0 0 t)
include hD
theorem mid (h : S G a b c d) (h' : S G a' b' c' d') {t : F} (ht : t ≠ 0) :
    S G (a * t * a' + b * c') (a * t * b' + b * d') (c * t * a' + d * c') (c * t * b' + d * d') :=
  ((h.mul (hD t 1 ht one_ne_zero)).mul h').v508012 (by ring) (by ring) (by ring) (by ring)
theorem up (h : S G a b 0 d) (hb : b ≠ 0) (x : F) : S G 1 x 0 1 := by
  by_cases hx : x = 0
  · exact hx ▸ hD 1 1 one_ne_zero one_ne_zero
  have h0 := h.det
  have ha : a ≠ 0 := fun e => h0 (by simp [e])
  have hd : d ≠ 0 := fun e => h0 (by simp [e])
  refine (((hD (x / b) d⁻¹ (div_ne_zero hx hb) (inv_ne_zero hd)).mul h).mul
    (hD (b / (x * a)) 1 (div_ne_zero hb (mul_ne_zero hx ha)) one_ne_zero)).v508012 ?_ ?_ ?_ ?_ <;> field_simp <;> ring
omit hD in
theorem w269440 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ∃ t, t ≠ 0 ∧ t * x = y := ⟨y / x, div_ne_zero hy hx, div_mul_cancel₀ y hx⟩
theorem v233583 (h : S G a b c d) (h' : S G a' b' c' d') (hc : c ≠ 0) (hd : d ≠ 0) (ha' : a' ≠ 0) (hc' : c' ≠ 0)
    (hn : b * c * (a' * d') - a * d * (b' * c') ≠ 0) (x : F) : S G 1 x 0 1 := by
  obtain ⟨t, h0, ht⟩ := w269440 (mul_ne_zero hc ha') (neg_ne_zero.2 (mul_ne_zero hd hc'))
  exact up hD ((mid hD h h' h0).v508012 rfl rfl (by linear_combination ht) rfl)
    (fun e => hn (by linear_combination (c * a') * e - a * b' * ht)) x
theorem v665726 (h2 : (2 : F) ≠ 0) (h : S G 0 b c d) (hd : d ≠ 0) (x : F) : S G 1 x 0 1 := by
  have h0 := h.det
  have hb : b ≠ 0 := fun e => h0 (by simp [e])
  have hc : c ≠ 0 := fun e => h0 (by simp [e])
  obtain ⟨t, h0, ht⟩ := w269440 (mul_ne_zero hb hc) (mul_ne_zero hd hd)
  exact v233583 hD h ((mid hD h h h0).v508012 (a' := b * c) (b' := b * d) (c' := d * c) (d' := 2 * d * d) (by ring) (by ring)
    (by ring) (by linear_combination ht)) hc hd (mul_ne_zero hb hc) (mul_ne_zero hd hc) (by simp [hb, hc, hd, h2]) x
theorem v645221 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (h5 : (5 : F) ≠ 0) (h : S G a b c d) (hb : b ≠ 0) (hc : c ≠ 0)
    (ht : a + d ≠ 0) (x : F) : S G 1 x 0 1 := by
  by_cases ha : a = 0
  · subst ha
    exact v665726 hD h2 h (by simpa using ht) x
  by_cases e : a * d + b * c = 0
  · have hd : d ≠ 0 := fun e' => by simp [e', hb, hc] at e
    obtain ⟨t, h0, ht⟩ := w269440 ha (mul_ne_zero h2 hd)
    refine v233583 hD h ((mid hD h h h0).v508012 (a' := a * d) (b' := 3 * b * d) (c' := 3 * c * d) (d' := -(d * d))
      (by linear_combination a * ht + e) (by linear_combination b * ht) (by linear_combination c * ht)
      (by linear_combination t * e - d * ht)) hc hd (mul_ne_zero ha hd) (by simp [h3, hc, hd]) ?_ x
    rw [show b * c * (a * d * -(d * d)) - a * d * (3 * b * d * (3 * c * d)) = 2 * (5 * (a ^ 2 * d ^ 4)) by
      linear_combination (-10 * a * d ^ 3) * e]
    exact mul_ne_zero h2 (mul_ne_zero h5 (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hd)))
  · obtain ⟨t, h0, ht⟩ := w269440 (mul_ne_zero ha ha) (neg_ne_zero.2 (mul_ne_zero hb hc))
    exact v665726 hD h2 ((mid hD h h h0).v508012 (by linear_combination ht) rfl rfl rfl)
      (fun e' => mul_ne_zero h.det e (by linear_combination (a * a) * e' - b * c * ht)) x
theorem all (hu : ∀ x, S G 1 x 0 1) (h : S G a b c d) (hc : c ≠ 0) (hn : a' * d' - b' * c' ≠ 0) : S G a' b' c' d' := by
  obtain ⟨t, h0, ht⟩ := w269440 h.det (neg_ne_zero.2 hc)
  obtain ⟨s, h1, hs⟩ := w269440 hc one_ne_zero
  have w : S G 0 1 1 0 := ((hD t s h0 h1).mul (((hu (-a * s)).mul h).mul (hu (-d * s)))).v508012
    (by linear_combination (-t * a) * hs) (by linear_combination (-s) * ht + (1 - t * b + t * a * d * s) * hs)
    (by linear_combination hs) (by linear_combination (-d * s) * hs)
  by_cases e : c' = 0
  · subst e
    have ha : a' ≠ 0 := fun e => hn (by simp [e])
    have hd : d' ≠ 0 := fun e => hn (by simp [e])
    exact ((hD a' d' ha hd).mul (hu (b' / a'))).v508012 (by ring) (by simp [mul_div_cancel₀ _ ha]) (by ring) (by ring)
  · obtain ⟨r, h2, hr⟩ := w269440 e one_ne_zero
    exact ((((hu (a' * r)).mul w).mul (hD c' (-(a' * d' - b' * c') * r) e (mul_ne_zero (neg_ne_zero.2 hn) h2))).mul
      (hu (d' * r))).v508012 (by linear_combination a' * hr) (by linear_combination (a' * d' * r + b') * hr) (by ring)
      (by linear_combination d' * hr)
end w581521.w306800.w969073

open w581521.w306800.w969073 Matrix in
theorem w581521.w306800.w020884 : w581521.w306800.w035720 := by
  rintro p _ hp G hD ⟨h, hG, ht, he⟩
  have hn : ∀ m : ℕ, 0 < m → m < 7 → (m : ZMod p) ≠ 0 := fun m h0 h7 e =>
    (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m p).1 e)).not_gt (by omega)
  have hD' : ∀ s t : ZMod p, s ≠ 0 → t ≠ 0 → S G s 0 0 t := fun s t hs ht =>
    ⟨GeneralLinearGroup.mkOfDetNeZero !![s, 0; 0, t] (by simp [det_fin_two_of, *]),
      hD _ fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | exact (hij rfl).elim, rfl⟩
  have h1 : S G (h.1 0 0) (h.1 0 1) (h.1 1 0) (h.1 1 1) := ⟨h, hG, eta_fin_two _⟩
  have h2 := he (h.1 0 0)
  rw [det_fin_two] at h2
  have hb : h.1 0 1 ≠ 0 := fun e => h2 (by simp [e])
  have hc : h.1 1 0 ≠ 0 := fun e => h2 (by simp [e])
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨g', m, e⟩ := all hD' (v645221 hD' (by exact_mod_cast hn 2 (by omega) (by omega))
    (by exact_mod_cast hn 3 (by omega) (by omega)) (by exact_mod_cast hn 5 (by omega) (by omega)) h1 hb hc
    (by rwa [trace_fin_two] at ht)) h1 hc (S.det (G := ⊤) ⟨g, trivial, eta_fin_two _⟩)
  exact (Units.ext (e.trans (eta_fin_two _).symm) : g' = g) ▸ m
