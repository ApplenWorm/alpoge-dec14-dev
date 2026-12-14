import P.M88889
import P.M57971

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

namespace w301860
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem w551204 (w : Valuation F Γ) (P : Polynomial K) (S : Finset ℕ) (hS : ∀ n ∉ S, P.coeff n = 0) :
    P.support.sup (fun n => w (ι (P.coeff n))) = S.sup (fun n => w (ι (P.coeff n))) := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn => Finset.le_sup (f := fun n => w (ι (P.coeff n))) ?_
    by_contra h
    exact (Polynomial.mem_support_iff.1 hn) (hS n h)
  · refine Finset.sup_le fun n _ => ?_
    by_cases h : P.coeff n = 0
    · simp [h]
    · exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Polynomial.mem_support_iff.2 h)

theorem w378771 {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) : w t = 1 := by
  have := hw.2 Polynomial.X
  simpa using this

theorem w773458 (t : F) : v878938 K t ⊆ v878938 K t⁻¹ := by
  intro w hw
  refine ⟨hw.1, fun P => ?_⟩
  have ht := w378771 hw
  have t0 : t ≠ 0 := by rintro rfl; simp at ht
  letI := invertibleOfNonzero (inv_ne_zero t0)
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap K F) t⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [Polynomial.aeval_def, ← e, map_mul, map_pow, map_inv₀, ht, inv_one, one_pow, mul_one,
    ← Polynomial.aeval_def, hw.2 P.reverse]
  have hd : ∀ n ∉ Finset.range (P.natDegree + 1), P.coeff n = 0 := fun n hn =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hn; omega)
  have hr : ∀ n ∉ Finset.range (P.natDegree + 1), P.reverse.coeff n = 0 := fun n hn => by
    simp at hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [w551204 w _ _ hr, w551204 w _ _ hd]
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le hn']
    exact Finset.le_sup (f := fun n => w (ι (P.coeff n))) (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun n hn => ?_
    have hn' : n ≤ P.natDegree := by simp at hn; omega
    have : P.coeff n = P.reverse.coeff (P.natDegree - n) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn']
    rw [this]
    exact Finset.le_sup (f := fun n => w (ι (P.reverse.coeff n))) (Finset.mem_range.2 (by omega))

theorem w977438 (t : F) : v878938 K t⁻¹ = v878938 K t :=
  Set.Subset.antisymm (by simpa using w773458 (K := K) t⁻¹) (w773458 t)

theorem w069549 {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) (g : F) (n : ℕ) : w (g / t ^ n) = w g := by
  rw [map_div₀, map_pow, w378771 hw, one_pow, div_one]

theorem v159054 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : Le K t⁻¹ g' r ↔ Le K t g r := by
  unfold Le
  rw [w977438]
  constructor <;> intro H w hw c hc
  · have := H w hw c hc
    rwa [e, w069549 hw] at this
  · rw [e, w069549 hw]
    exact H w hw c hc

theorem w170124 {t g' g : F} (n : ℕ) (e : g' = g / t ^ n) (r : ℝ) : v574918 K t⁻¹ g' r ↔ v574918 K t g r :=
  exists_congr fun r' => and_congr_right fun _ => v159054 n e r'

theorem v218856 {t g : F} {r : ℝ} : Le K t (-g) r ↔ Le K t g r := by
  unfold Le
  simp only [Valuation.map_neg]

def v458770 : Fin 4 → Fin 4 := ![2, 3, 0, 1]
theorem w407814 : v458770 0 = 2 := rfl
theorem w114934 : v458770 1 = 3 := rfl
theorem w697900 : v458770 2 = 0 := rfl
theorem w541030 : v458770 3 = 1 := rfl
theorem w421590 : ∀ i j : Fin 4, i ≠ j → v458770 i ≠ v458770 j := by decide

def w124998 (a : Fin 4 → F) : Fin 4 → F := fun k => a (v458770 k) / a 1

theorem w631304 (D : Derivation K F F) (b : Fin 4 → F) {s : F} (hs : s ≠ 0) (i j : Fin 4) :
    v132842 D (fun k => b k / s) i j = v132842 D b i j / s ^ 2 := by
  have hd : ∀ x, D (x / s) = (D x - x / s * D s) / s := fun x => by
    have e : D x = D (x / s * s) := by rw [div_mul_cancel₀ x hs]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e
    rw [eq_div_iff hs]
    linear_combination -e
  simp only [v132842, hd]
  field_simp
  ring

section
variable [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem w370840 (hs : v232698 D a la) : w124998 a 1 = (a 1)⁻¹ := by
  simp only [w124998, w114934, hs.one, one_div]

theorem w942608 (i : Fin 4) : w124998 a i = a (v458770 i) / a 1 ^ 1 := by rw [pow_one]; rfl

theorem w366446 (hs : v232698 D a la) (i j : Fin 4) :
    w837989 D (w124998 a) (-la) i j = -w837989 D a la (v458770 i) (v458770 j) / a 1 ^ 2 := by
  simp only [w837989]
  rw [show w124998 a = (fun k => a (v458770 k) / a 1) from rfl, w631304 D _ (hs.w333840.ne 1)]
  show v132842 D a (v458770 j) (v458770 i) / a 1 ^ 2 / ι (-la) = -(v132842 D a (v458770 j) (v458770 i) / ι la) / a 1 ^ 2
  rw [map_neg, div_neg]
  ring

theorem w925527 (hs : v232698 D a la) : v232698 D (w124998 a) (-la) := by
  have a1 := hs.w333840.ne 1
  have w734877 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.w333840.eq
  have w376869 : ∀ x : F, (x / a 1) ^ 8 = x ^ 8 * (a 1 ^ 8)⁻¹ := fun x => by rw [div_pow, div_eq_mul_inv]
  refine ⟨hs.flow, hs.w482450, ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, neg_ne_zero.2 hs.ne, ?_, ?_⟩
  · simp only [w124998, w407814, w114934, w697900, w541030, hs.one, w376869]
    linear_combination (-(a 1 ^ 8)⁻¹) * w734877
  · intro i
    exact div_ne_zero (hs.w333840.ne _) a1
  · intro h
    simp only [w124998, w407814, w114934, hs.one, w376869] at h
    have h' := mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h
    exact hs.w333840.off.1 (by linear_combination w734877 + h')
  · intro h
    simp only [w124998, w407814, w697900, w376869] at h
    exact hs.w333840.off.2.1 (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 8 a1)) h).symm
  · intro h
    simp only [w124998, w407814, w541030, w376869, ← add_mul] at h
    have h' := (mul_eq_zero.1 h).resolve_right (inv_ne_zero (pow_ne_zero 8 a1))
    apply hs.w333840.off.2.2
    rw [hs.one]
    linear_combination w734877 + h'
  · intro i j hij
    rw [show w124998 a = (fun k => a (v458770 k) / a 1) from rfl, w631304 D _ a1]
    exact div_ne_zero (hs.w333840.w727026 _ _ (w421590 i j hij)) (pow_ne_zero 2 a1)
  · intro u hu i j hij
    have hm : ∀ k, u (w124998 a k) = u (a (v458770 k)) * (u (a 1))⁻¹ := fun k => by
      rw [show w124998 a k = a (v458770 k) / a 1 from rfl, map_div₀, div_eq_mul_inv]
    have H := hs.w782589 u hu (v458770 i) (v458770 j) (w421590 i j hij)
    unfold w469703.n746359 at H ⊢
    simp only [hm]
    refine le_antisymm (max_le (Finset.le_sup (f := fun k => u (a (v458770 k)) * (u (a 1))⁻¹) (Finset.mem_univ i))
      (Finset.le_sup (f := fun k => u (a (v458770 k)) * (u (a 1))⁻¹) (Finset.mem_univ j))) (Finset.sup_le fun k _ => ?_)
    have hk : u (a (v458770 k)) ≤ max (u (a (v458770 i))) (u (a (v458770 j))) :=
      (Finset.le_sup (f := fun k => u (a k)) (Finset.mem_univ (v458770 k))).trans_eq H.symm
    rcases le_max_iff.1 hk with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · exact le_max_of_le_right (mul_le_mul_left h _)
  · simp only [w124998, w541030]
    exact div_self a1
  · intro i j
    rw [w370840 hs]
    refine ⟨(v159054 1 (w942608 i) 1).2 (hs.le (v458770 i) (v458770 j)).1, ?_⟩
    rw [v159054 2 (w366446 hs i j) 1, v218856]
    exact (hs.le _ _).2
  · rw [w370840 hs, w170124 2 (g := w837989 D a la 0 2 - a 0 * a 2) ?_ 1]
    · exact hs.speed
    · rw [w366446 hs]
      simp only [w124998, w407814, w697900, w837989, v132842]
      ring

theorem w503777 (hs : v232698 D a la) : Transcendental K (a 1) := by
  intro h
  obtain ⟨c, hc⟩ := hs.w482450.2 _ h
  apply hs.w333840.w727026 1 3 (by decide)
  simp [v132842, hs.one, ← hc]

theorem v829077 (hSp : v816579) (w603770 : v941921) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : w386538 D) (hs : v232698 D a la) :
    w131981 D a la :=
  ⟨hs, hSp K F D a la h2 hs.w482450 (w503777 hs), w603770 K F D a la h2 hwi hs⟩

theorem w149052 (hs : v232698 D a la) : w233073 (w124998 a) = w776876 a / a 1 ^ 1 := by
  have a1 := hs.w333840.ne 1
  simp only [w233073, w776876, w124998, w697900]
  field_simp <;> ring

theorem w561130 (hs : v232698 D a la) : w776876 (w124998 a) = w233073 a / a 1 ^ 1 := by
  simp only [w233073, w776876, w124998, w407814, w114934, hs.one]
  ring

theorem w936312 (hs : v232698 D a la) : w262278 K (w124998 a) ↔ w262278 K a := by
  unfold w262278
  rw [w370840 hs, v159054 1 (w149052 hs), v159054 1 (w561130 hs)]
  exact and_comm

theorem w091658 (hs : v232698 D a la) : v810778 K (w124998 a) ↔ v810778 K a := by
  unfold v810778
  rw [w370840 hs, w170124 1 (w149052 hs), w170124 1 (w561130 hs)]
  exact and_comm

theorem w253954 (hs : v232698 D a la) (v : K) : w788159 K (w124998 a) v ↔ w788159 K a v := by
  have a1 := hs.w333840.ne 1
  have e1 : w233073 (w124998 a) - ι v * (1 + (a 1)⁻¹) = (w776876 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [w233073, w776876, w124998, w697900]
    field_simp <;> ring
  have e2 : w776876 (w124998 a) - ι v * (1 + (a 1)⁻¹) = (w233073 a - ι v * (1 + a 1)) / a 1 ^ 1 := by
    simp only [w233073, w776876, w124998, w407814, w114934, hs.one]
    field_simp <;> ring
  unfold w788159
  rw [w370840 hs, w170124 1 e1, w170124 1 e2]
  exact and_comm

theorem w182864 (hs : v232698 D a la) : w597018 K (w124998 a) ↔ w597018 K a := by
  unfold w597018
  simp only [w253954 hs]

theorem w695371 (hs : v232698 D a la) {r : ℝ} (h : w483981 K (w124998 a 1) (w124998 a 0) (w124998 a 1) (w124998 a 2) r) :
    w483981 K (a 1) (a 2) 1 (a 0 * a 1) r := by
  have a1 := hs.w333840.ne 1
  obtain ⟨k, c, hk, hc, h⟩ := h
  refine ⟨k, c, hk, hc, ?_⟩
  rw [w370840 hs] at h
  refine (v159054 2 ?_ r).1 h
  simp only [w124998, w407814, w697900]
  field_simp <;> ring

theorem w225855 (h2 : ‖(2 : K)‖ = 1 / 2) (hR : w131981 D a la) : w597018 K a → ¬ w262278 K a := by
  rintro ⟨v, w573381, -, ⟨r', hr', hle⟩, -⟩ ⟨hd, -⟩
  haveI := hR.w795022
  obtain ⟨Φ, -⟩ := hR.v761929 ∅ Set.finite_empty
  have hw := Φ.w290733 Φ.root
  have hl : v836415 (1 / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨c, hc1, w009678⟩ := w996636 h2 (max_lt (hr'.trans_eq w573381) hl)
  have e1 := hle _ hw c ((le_max_left _ _).trans hc1)
  have e2 := hd _ hw c ((le_max_right _ _).trans hc1)
  have h1 : (Φ.S Φ.root).w579066 (ι (1 : K)) = 1 := by simp
  have w127315 : (Φ.S Φ.root).w579066 (ι c) < 1 := by
    refine lt_of_not_ge fun h => ?_
    have := (hw.1 1 c).1 (by rw [h1]; exact h)
    rw [norm_one] at this
    linarith
  have w454046 : (Φ.S Φ.root).w579066 (ι v) = 1 := by
    rw [← h1]
    exact le_antisymm ((hw.1 v 1).2 (by rw [w573381, norm_one])) ((hw.1 1 v).2 (by rw [w573381, norm_one]))
  have wl : 1 ≤ (Φ.S Φ.root).w579066 (1 + a 1) := by
    have := Φ.w278090 Φ.root (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, add_comm] at this
  have := Valuation.map_sub_le _ e2 e1
  rw [sub_sub_cancel, map_mul, w454046, one_mul] at this
  exact absurd (wl.trans this) (not_le.2 w127315)
end

theorem v044035 [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {D : Derivation K F F} {a : Fin 4 → F} {la : K}
    (hSp : v816579) (w603770 : v941921) (w313416 : One) (w210011 : v033979) (w398506 : v599322)
    (w177808 : w960669) (w149453 : v849713) (w340959 : w260015) (h2 : ‖(2 : K)‖ = 1 / 2) (hwi : w386538 D)
    (hs : v232698 D a la) (hg : w597018 K a ∨ v810778 K a ∧ w518530 K a) : w619517 (w982453 a) := by
  have hR := v829077 hSp w603770 h2 hwi hs
  have w907243 := v829077 hSp w603770 h2 hwi (w925527 hs)
  have hnd : ¬ w262278 K a := by
    rcases hg with g | ⟨-, f⟩
    · exact w225855 h2 hR g
    · exact w398506 K F D a la h2 hR f
  have hgd : w597018 K a ∨ v810778 K a := hg.imp id And.left
  have hF := w313416 K F D a la h2 hR hgd hnd
  obtain ⟨hC, hQ⟩ := w210011 K F D a la h2 hR hF
  have w115941 := w313416 K F D (w124998 a) (-la) h2 w907243 (by rwa [w182864 hs, w091658 hs]) (by rwa [w936312 hs])
  obtain ⟨-, w544475⟩ := w210011 K F D (w124998 a) (-la) h2 w907243 w115941
  have hN : w623087 K a (v836415 (1 / 2)) := ⟨hQ, w695371 hs w544475⟩
  obtain ⟨r, hr, w271105⟩ := w177808 K F D a la h2 hR hC hN
  exact w340959 K F D a la h2 hR hC (w149453 K F D a la h2 hR hC r hr w271105)

theorem w289529 {R : Type} [Field R] {u v : Fin 4 → R} (τ : Equiv.Perm (Fin 4)) (μ : R) (hμ : μ ≠ 0)
    (h : ∀ k, u k = μ ^ 8 * v (τ k)) : w619517 u → w619517 v := by
  rintro ⟨σ, α, A, B, C, E, hα, h0, h1, h2, h3, e1, e2⟩
  have w844132 : μ ^ 8 ≠ 0 := pow_ne_zero 8 hμ
  refine ⟨σ.trans τ, α, A / μ, B / μ, C / μ, E / μ, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, h0, h, Equiv.trans_apply, mul_div_cancel_left₀ _ w844132]
  · rw [div_pow, h1, h, Equiv.trans_apply, mul_div_cancel_left₀ _ w844132]
  · rw [div_pow, h2, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ w844132]
  · rw [div_pow, h3, h, Equiv.trans_apply, neg_div, mul_div_cancel_left₀ _ w844132]
  · calc (A / μ) ^ 2 + (B / μ) ^ 2 = (A ^ 2 + B ^ 2) / μ ^ 2 := by ring
      _ = α * (C / μ) * (E / μ) := by rw [e1]; ring
  · calc (C / μ) ^ 2 + (E / μ) ^ 2 = (C ^ 2 + E ^ 2) / μ ^ 2 := by ring
      _ = α * (A / μ) * (B / μ) := by rw [e2]; ring

theorem v037707 {D : Derivation K F F} {ζ : K} (hζ : ζ ^ 8 = -1) {a : Fin 4 → F} (hs : w376741.w897359 D a) (i : Fin 3) :
    w619517 (w982453 fun j => w376741.w002935 (ι ζ) i a j / w376741.w002935 (ι ζ) i a 3) → w619517 (w982453 a) := by
  have w678004 : (ι ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have z0 : ι ζ ≠ 0 := by
    intro h
    rw [h] at w678004
    norm_num at w678004
  have a0 := hs.ne
  have a1 := hs.ne 1
  have a3 := hs.ne 3
  fin_cases i
  · refine w289529 1 (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [w982453, w376741.w002935, a3] <;> field_simp
  · refine w289529 (Equiv.swap 1 2) (a 3)⁻¹ (inv_ne_zero a3) fun k => ?_
    fin_cases k <;> simp [w982453, w376741.w002935, a3, Equiv.swap_apply_of_ne_of_ne] <;> field_simp
  · refine w289529 (Equiv.swap 1 3) (ι ζ / a 1) (div_ne_zero z0 a1) fun k => ?_
    fin_cases k <;> simp [w982453, w376741.w002935, a1, z0, div_pow, mul_pow, w678004, Equiv.swap_apply_of_ne_of_ne] <;>
      field_simp <;> ring
end w301860

theorem w910509 : w306862 := by
  intro hSp w603770 hSt w313416 w210011 w398506 w177808 w149453 w340959 K F _ _ _ _ _ _ D a _ h2 hfl hcu hwi w050337
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 8)
  obtain ⟨i, la, h⟩ := hSt K F D a ζ h2 hζ hfl hcu hwi w050337
  dsimp only at h
  exact w301860.v037707 hζ w050337 i (w301860.v044035 hSp w603770 w313416 w210011 w398506 w177808 w149453 w340959 h2 hwi h.1 h.2)

end w439130.w208215
