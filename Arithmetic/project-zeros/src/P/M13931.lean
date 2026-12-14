module

public import P.M62985
public import P.M45787
public import P.M76972

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w646086 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  v747052.Sub.v361912 fun v => (A.w199037 ℓ (𝔟.w324956 (F.E.g v) b)).map (w165934 (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem w650295 (ℓ : Nat.Primes) {𝔟 : w657597 A.M} (w028456 : 𝔟.w015542) {b i : ℕ} (hb : 1 ≤ b) (w521748 : b ≤ i)
    (hi : i ≤ 2 * F.w669257) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.v857391 * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.w199037 ℓ (𝔟.b e)).map (F.w274405 b e)) (F.w646086 ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.w869371 ℓ v * w883580.v121985 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := w321584.w485806 F ℓ w028456 hb w521748 hi hε
  refine ⟨e, ?_⟩
  have hU := w321584.w367518 F ℓ 𝔟 b i
  have w631905 := w924590.w668624 (A.pl ℓ).T.tow924590
    (v747052.Sub.v361912 fun v => A.w199037 ℓ (𝔟.w324956 (F.E.g v) b))
    ((A.w199037 ℓ (𝔟.b e)).map (F.w274405 b e) ⊔ F.w646086 ℓ 𝔟 b i) (F.w646086 ℓ 𝔟 b i)
  rw [w924590.w899563] at w631905
  unfold w646086 at w631905 ⊢
  rw [hU] at w631905
  set s : ℝ := ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have w329337 : (b : ℝ) ≤ i := by exact_mod_cast w521748
  have w055743 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.v857391 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.v857391 * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.v857391 * (i * b) * s = 𝔟.v857391 * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at w631905
    have h2 := w631905.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.v857391 * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end w831772

end w920300.w403676
