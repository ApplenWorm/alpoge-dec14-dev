module
public import P.M85044
public import P.M48255
public import P.M96062
public import P.M32847
public import P.M26796
public import P.M68689
public import P.M79814
public import P.M80787
public import P.M86677
public import P.M49581
public import P.M20613
public import P.M54693

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341.w486722
open w357961 w903466 v767560

namespace w431407

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w142200 {k : ℕ} (w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, w904492.w881701 (w858857 v) 0 ^ (2 * R v)

theorem w792609 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (w904492.w881701 g 0).map φ = w904492.w881701 (g.map φ) 0 := by
  simp [w904492.w881701, Matrix.map_apply]

theorem w468322 {k : ℕ} (E : h.w555175 k) (e e' : ℕ) :
    w904492.w165934 E.w524508 e e' = toF (w904492.w165934 (w142200 E.w858857 E.R) e e') := by
  show _ = (w904492.w165934 (w142200 E.w858857 E.R) e e').map (algebraMap (𝓞 L) L)
  rw [w904492.w095231]
  congr 1
  simp only [w904492.v999155.w524508, w142200, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, w792609]

theorem w210106 {k : ℕ} (E : h.w555175 k) (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k)
    (hE : E.w540751 q E') (e e' : ℕ) :
    (w904492.w165934 (w142200 E.w858857 E.R) e e').map q.1.ι = w904492.w165934 E'.w524508 e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [w904492.w095231]
  congr 1
  simp only [w904492.v999155.w524508, w142200, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, w792609]

theorem w042223 {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (tov129527 t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = w837720 L t := by
  ext i j
  simp [toF, tov129527, w837720]

theorem w515820 {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (tov129527 t : Matrix κ' κ (𝓞 L)).map ι = w837720 (w637941 P) t := by
  ext i j
  simp [tov129527, w837720]

theorem w667073 {k : ℕ} (E : h.w555175 k) (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k)
    (hE : E.w540751 q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (v747052.Sub.v361912 fun _ : J => E.w915440 e) ≤ v747052.Sub.v361912 fun _ : J => E'.w915440 e := by
  rw [v747052.Sub.v288430, v747052.Sub.v288430]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.w915440 e).v663963 (w996693 L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.w915440 e).v663963 (w996693 L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (w996693 L fun i : Fin e => (i, j)) = toF (w996693 (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, w973575]
  rw [h2] at h1
  refine h1.trans (((h.res q).w675803 _ _).trans ?_)
  rw [w973575]
  exact v747052.Sub.v698166 _ (h.w864523 E q E' hE e)

theorem w797744 {k : ℕ} (E : h.w555175 k) (e : ℕ) : h.W.v968609 (E.w915440 e) := by
  unfold w904492.v999155.w915440
  exact w904492.w327440.w259242 fun v =>
    v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)

theorem w272007 {k : ℕ} (E : h.w555175 k) (e : ℕ) (he : e ≤ 2 * E.w492462) (q : v921748 L)
    (E' : w904492.v999155 (h.A.res q.1.P).M k) (hE : E.w540751 q E')
    (hfin : (h.w683382 q).v918804 (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L))
      (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e) ≠ ∞) :
    w919496.rel ((h.res q).red (E.w977455 e e)) (E'.w977455 e e) ≤
      ((h.w683382 q).v918804 (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L))
        (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e)).toReal := by
  have w181890 : E'.w492462 = E.w492462 := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.w492462 + 1) = e := by omega
  have hF : E.w977455 e e = (E.w643321 e (e + 2 * E.w492462)).v663963 (w904492.w165934 E.w524508 e (e + 2 * E.w492462)) := by
    unfold w904492.v999155.w977455
    rw [hm]
  have hF' : E'.w977455 e e = (E'.w643321 e (e + 2 * E.w492462)).v663963 (w904492.w165934 E'.w524508 e (e + 2 * E.w492462)) := by
    unfold w904492.v999155.w977455
    rw [w181890, hm]
  have w513829 : E.w643321 e (e + 2 * E.w492462) = (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e).map
      (toF (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L))) := by
    rw [w272062.w179386, w042223]
  have s1 : (h.res q).red (E.w977455 e e) ≤
      ((h.res q).red (E.w643321 e (e + 2 * E.w492462))).v663963 (w904492.w165934 E'.w524508 e (e + 2 * E.w492462)) := by
    rw [hF, w468322, ← w210106 h E q E' hE]
    exact (h.res q).w675803 _ _
  have s2 : w919496.rel ((h.res q).red (E.w977455 e e)) (E'.w977455 e e) ≤
      w919496.rel ((h.res q).red (E.w643321 e (e + 2 * E.w492462))) (E'.w643321 e (e + 2 * E.w492462)) := by
    rw [hF']
    refine (w919496.w473026 s1 _).trans ?_
    have := w924590.w623030 _ (w904492.w165934 E'.w524508 e (e + 2 * E.w492462))
      ((h.res q).red (E.w643321 e (e + 2 * E.w492462))) (E'.w643321 e (e + 2 * E.w492462))
    rw [← w322504.w377411, ← w322504.w377411]
    exact ENNReal.toReal_mono (w322504.w306537 _ _) this
  have w624511 : ((h.res q).red (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e)).map
      ((tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.w643321 e (e + 2 * E.w492462) := by
    rw [w272062.w179386, w515820]
    exact v747052.Sub.v146988 _ (w667073 h E q E' hE e _)
  have w886459 := (h.res q).w817150 (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L))
    (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e)
  refine s2.trans ((w919496.w895721 _ w624511).trans ?_)
  rw [← w322504.w377411, w513829]
  exact ENNReal.toReal_mono hfin w886459

end w431407

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

open w431407 in
theorem w394563 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.w492462 →
    ∃ g : v921748 L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (v921748 L), ∑ q ∈ s, g q * h.w866283 q ≤ w877549 h c E 1) ∧
      ∀ (q : v921748 L) (E' : w904492.v999155 (h.A.res q.1.P).M k), E.w540751 q E' →
        w919496.rel ((h.res q).red (E.w977455 e e)) (E'.w977455 e e) ≤ g q := by
  obtain ⟨c, hc, w573381⟩ := w198104 h
  refine ⟨c, hc, fun {k} E e he1 w441559 => ?_⟩
  have hX : h.W.v968609 (v747052.Sub.v361912 fun _ : Fin (e + 2 * E.w492462 - e + 1) => E.w915440 e) :=
    w929122 h _ fun _ => w797744 h E e
  obtain ⟨hfin, hsum⟩ := w289911 h (tov129527 (w272062.w017790 e (e + 2 * E.w492462)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (w573381 E e he1 w441559),
    fun q E' hE => w272007 h E e w441559 q E' hE (hfin q)⟩

end w883580.Field.w696189.w098341.w486722
