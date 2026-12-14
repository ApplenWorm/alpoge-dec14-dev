module

public import P.M67033
public import P.M41945
public import P.M02149
public import P.M45787
public import P.M18295

@[expose] public section

noncomputable section

namespace w920300.w403676.w364719

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial
open scoped ENNReal

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w445682 {𝔟 : w657597 A.M} (w028456 : 𝔟.w015542) : 0 ≤ 𝔟.v857391 := by
  have h := w322504.w847496 (𝔟.w324956 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [w657597.w476950 𝔟 (by simp) 1] at h
  simpa using h

theorem w370900 (r : ℤ[X]) (b : ℕ) :
    w837720 ℚ (w165934 r b b) = w165934 (r.map (Int.castRingHom ℚ)) b b :=
  w095231 (Int.castRingHom ℚ) r b b

theorem w678617 (ℓ : Nat.Primes) {𝔟 : w657597 A.M} (w028456 : 𝔟.w015542) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ w871843 F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (w871843 F ℓ 𝔟 b m)
        ((I ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 q b b)).map (w165934 p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.v857391)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.v857391 - (A.pl ℓ).T.v857391 I) := by
  have hg := w321584.w980317 F m
  have w271607 : (A.pl ℓ).T.v229830 (w871843 F ℓ 𝔟 b m) := (A.w087250 ℓ _).1
  have hJC : w871843 F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := w271607.1
  have hlg : w322504.w553964 (𝔟.w324956 (F.E.g m) b) = b * 𝔟.v857391 := w657597.w476950 𝔟 hg b
  have w132024 : (A.pl ℓ).T.v857391 (w871843 F ℓ 𝔟 b m) = b * 𝔟.v857391 := by
    rw [← hlg]
    exact (A.w087250 ℓ _).2
  have hstab : ∀ r : ℤ[X], (w871843 F ℓ 𝔟 b m).map (w165934 r b b) ≤ w871843 F ℓ 𝔟 b m := fun r =>
    (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone (by
      rw [w370900]
      exact w657597.w871760 𝔟 hg _ b))
  have w841431 : w165934 q b b * w165934 f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.w139252.v460876.w508642, ← Loc.w139252.v460876.w849431]
    exact Loc.w139252.v460876.w217442 fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have w683248 : (A.pl ℓ).T.w857491 (padicValInt ℓ c : ℕ) (w871843 F ℓ 𝔟 b m) ≤
      (w871843 F ℓ 𝔟 b m).map (w165934 q b b) := by
    rw [← A.w391798 ℓ _ hJC c hc, ← w841431, ← v747052.Sub.v708928]
    exact v747052.Sub.v146988 _ (hstab f')
  have hX : ((𝔟.w324956 (F.E.g m) b).map (w837720 ℚ (w165934 (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.w324956 (F.E.g m) b := by
    rw [w321584.w466520]
    exact w657597.w871760 𝔟 hg _ b
  have h1 := w924590.w668624 (A.pl ℓ).T.tow924590 (w871843 F ℓ 𝔟 b m)
    ((w871843 F ℓ 𝔟 b m).map (w165934 p b b))
    ((I ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 q b b)).map (w165934 p b b))
  have h2 := w924590.w112482 (A.pl ℓ).T.tow924590 (w165934 p b b) (w871843 F ℓ 𝔟 b m)
    (I ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 q b b))
  have h3 : (A.pl ℓ).T.rel (w871843 F ℓ 𝔟 b m) ((w871843 F ℓ 𝔟 b m).map (w165934 p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.v857391)) := by
    rw [← hlg]
    exact w910595 ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (w871843 F ℓ 𝔟 b m) (I ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.v857391 - (A.pl ℓ).T.v857391 I) := by
    refine (w842836.w895721 _ (sup_le_sup_left w683248 I)).trans ?_
    refine (w264220 _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [w014718 _ hI w271607 hIJ, w132024]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end w920300.w403676.w364719
