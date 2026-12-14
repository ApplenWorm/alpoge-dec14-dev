module

public import P.M62985
public import P.M41945
public import P.M85005
public import P.M96037
public import P.M54467
public import P.M57306
public import P.M40393

@[expose] public section

noncomputable section

namespace w920300.w403676.w321584

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w364719
open scoped ENNReal

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w485806 (ℓ : Nat.Primes) {𝔟 : w657597 A.M} (w028456 : 𝔟.w015542) {b i : ℕ}
    (hb : 1 ≤ b) (w521748 : b ≤ i) (hi : i ≤ 2 * F.w669257) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (v747052.Sub.v361912 fun v => A.w199037 ℓ (𝔟.w324956 (F.E.g v) b))
          ((A.w199037 ℓ (𝔟.b e)).map (F.w274405 b e) ⊔
            v747052.Sub.v361912 fun v => (A.w199037 ℓ (𝔟.w324956 (F.E.g v) b)).map
              (w165934 (((F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.w869371 ℓ v * w883580.v121985 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.v857391 := w445682 w028456
  have w703266 : ∀ m, 0 ≤ F.w869371 ℓ m := fun m => by unfold w831772.w869371; positivity
  have w472461 : ∀ m : Fin k, 0 ≤ w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => w883580.w866371 ℓ w028456 _ _
  choose f' c hc0 w144612 hqf using fun m => w029626 F ℓ w521748 hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.w869371 ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [w703266 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, w386953⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.w869371 ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.w869371 ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have w000881 : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.v857391 - w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.v857391 (w817146 F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (w287296 F ℓ w028456 b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 w000881
  have w004449 := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, w871843 F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.w087250 ℓ _).1.1
  have hB : w054699 F ℓ 𝔟 b (E + k * b) ⊔ w996485 F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.w944867 _ _ (A.w087250 ℓ _).1.1)
      (w360996 _ _ fun v => (A.pl ℓ).T.w944867 _ _ (hJC v))
  have w517688 := sup_le (w796652 F ℓ 𝔟 b (E + k * b)) (w953236 F ℓ 𝔟 b i)
  have hsplit := w474194 (A.pl ℓ).T (w871843 F ℓ 𝔟 b) hJC hB w517688 _
    (fun m => w813263 F ℓ 𝔟 w521748 (e' := E) (e := E + k * b) le_rfl m)
  have w925635 : ∀ m : Fin k, (A.pl ℓ).T.rel (w871843 F ℓ 𝔟 b m)
      ((w817146 F ℓ 𝔟 b E m ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 (w662763 F b i m) b b)).map
        (w165934 (w697477 F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((w697477 F b m).coeff 0) * (b * 𝔟.v857391)) +
        ENNReal.ofReal (F.w869371 ℓ m * (w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (w678617 F ℓ w028456 m ((A.pl ℓ).T.w944867 _ _ (A.w087250 ℓ _).1.1)
      (w601199 F ℓ 𝔟 b E m) (w697477 F b m) (w662763 F b i m) (f' m) (w929852 F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := w004449 m
    have h3 : 0 ≤ w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [w472461 m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.v857391 - (A.pl ℓ).T.v857391 (w817146 F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.w869371 ℓ m * (w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (w144612 m) h3
  have w703883 : ∑ m, (padicValInt ℓ ((w697477 F b m).coeff 0) : ℝ) * (b * 𝔟.v857391) =
      𝔟.v857391 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) := by
    rw [← Finset.sum_mul, w137461 F ℓ b]
    ring
  have w182475 : ∑ m, F.w869371 ℓ m * (w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.w869371 ℓ v * w883580.v121985 ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.w869371 ℓ m ≤ ε := by
      rw [← w386953]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.w869371 ℓ m * (w883580.v121985 ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.w869371 ℓ v * w883580.v121985 ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.w869371 ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (v747052.Sub.v361912 (w871843 F ℓ 𝔟 b)) (w054699 F ℓ 𝔟 b (E + k * b) ⊔ w996485 F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => w925635 m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (w703266 m) (by linarith [w472461 m])),
    w703883, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal w182475).trans ENNReal.ofReal_add_le)

end w920300.w403676.w321584
