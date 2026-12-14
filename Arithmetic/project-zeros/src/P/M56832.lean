module

public import P.M62985
public import P.M13931
public import P.M18295
public import P.M83759
public import P.M55779
public import P.M73654
public import P.M90939

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466
open scoped ENNReal NNReal

namespace w808617

theorem w255395 (T : v556251) {ι κ : Type} [Fintype ι] [Fintype κ] (S : T.Sub ι) :
    S.map (0 : Matrix κ ι ℤ) = ⊥ := by
  have h0 : (0 : Matrix κ ι ℤ) = (0 : Matrix κ (Fin 0) ℤ) * (0 : Matrix (Fin 0) ι ℤ) := by simp
  have h1 : S.map (0 : Matrix (Fin 0) ι ℤ) = ⊥ := by
    apply Subtype.ext
    exact Subsingleton.elim _ _
  rw [h0, ← v747052.Sub.v708928, h1, v747052.Sub.v985778]

theorem w531716 {M : Type} [AddCommMonoid M] {w669257 b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * w669257)
    (f : ℕ → M) :
    ∑ i ∈ w897269 w669257 b, f i = ∑ t ∈ Finset.range (2 * w669257 / b), f (2 * w669257 - t * b) := by
  unfold w897269
  rw [Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h)]
  have hnb : 2 * w669257 / b * b = 2 * w669257 := Nat.div_mul_cancel w457901
  refine Finset.sum_nbij' (fun s => 2 * w669257 / b - s) (fun t => 2 * w669257 / b - t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro t ht
    simp only [Finset.mem_range] at ht
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    have h1 : s * b ≤ 2 * w669257 / b * b := Nat.mul_le_mul_right _ hs.2
    rw [Nat.sub_mul, hnb]
    congr 1
    rw [hnb] at h1
    generalize s * b = u at *
    omega

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w702475 {b t : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) (ht : t < 2 * F.w669257 / b) :
    t * b + b ≤ 2 * F.w669257 ∧ 2 * F.w669257 - t * b ∈ w897269 F.w669257 b := by
  have hnb : 2 * F.w669257 / b * b = 2 * F.w669257 := Nat.div_mul_cancel w457901
  have h1 : (t + 1) * b ≤ 2 * F.w669257 / b * b := Nat.mul_le_mul_right _ ht
  rw [hnb, add_mul, one_mul] at h1
  refine ⟨h1, ?_⟩
  unfold w897269
  refine Finset.mem_image.2 ⟨2 * F.w669257 / b - t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.sub_mul, hnb]

theorem w778469 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257)
    (B : ℕ → w657597 A.M) {t : ℕ} (ht : t < 2 * F.w669257 / b) (e : ℕ) :
    (A.w199037 ℓ ((B (2 * F.w669257 - t * b)).b e)).map (F.w274405 b e) ≤
      (v113546 (A.pl ℓ).T (A.w199037 ℓ ((F.w255194 b B).map (w837720 ℚ F.v139598))) (fun s => w544013 F b (s * b)) t).map
        (w544013 F b (t * b)) := by
  obtain ⟨hR, hi⟩ := w702475 F hb w457901 ht
  rw [← w782116 F (m := t * b) hR e, ← v747052.Sub.v708928]
  apply v747052.Sub.v146988
  have hsub : 2 * F.w669257 - (2 * F.w669257 - t * b) = t * b := by
    generalize t * b = u at hR ⊢
    omega
  have hq := w224622 F hb w457901 B hi e
  rw [hsub] at hq
  suffices h : ∀ s ≤ t, (A.w199037 ℓ ((B (2 * F.w669257 - t * b)).b e)).map (lift F (t * b) e) ≤
      v113546 (A.pl ℓ).T (A.w199037 ℓ ((F.w255194 b B).map (w837720 ℚ F.v139598))) (fun s => w544013 F b (s * b)) s from
    h t le_rfl
  intro s
  induction s with
  | zero => intro _; exact (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone hq)
  | succ s ih =>
    intro hs
    refine le_inf (ih (by omega)) ?_
    have w718680 : s * b + b ≤ t * b := by
      have := Nat.mul_le_mul_right b (show s + 1 ≤ t by omega)
      rwa [add_mul, one_mul] at this
    have h0 : ((A.w199037 ℓ ((B (2 * F.w669257 - t * b)).b e)).map (lift F (t * b) e)).map
        (w544013 F b (s * b)) = ⊥ := by
      rw [v747052.Sub.v708928, w769907 F w718680 e, w255395]
    exact v747052.Sub.v750146.1 h0.le

theorem w950794 (u : Finset ℕ) (f : ℕ → ℝ) :
    ENNReal.ofReal (∑ t ∈ u, f t) ≤ ∑ t ∈ u, ENNReal.ofReal (f t) := by
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

end w808617

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

open w808617 in
theorem w791256 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (w457901 : b ∣ 2 * F.w669257) {B : ℕ → w657597 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).w015542) :
    ENNReal.ofReal (1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) ≤
      A.w546686 ℓ F.v139598 (F.w255194 b B) +
        ENNReal.ofReal (∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) := by
  classical
  have w914168 : A.w199037 ℓ ((F.w255194 b B).map (w837720 ℚ F.v139598)) ∈ (A.pl ℓ).T.C _ := (A.w087250 ℓ _).1.1
  have w287275 : (A.w199037 ℓ (F.w255194 b B)).map F.v139598 ∈ (A.pl ℓ).T.C _ :=
    (A.pl ℓ).T.w944867 F.v139598 _ (A.w087250 ℓ _).1.1
  have hBA : (A.w199037 ℓ (F.w255194 b B)).map F.v139598 ≤ A.w199037 ℓ ((F.w255194 b B).map (w837720 ℚ F.v139598)) :=
    A.w536965 ℓ F.v139598 _
  have hsplit := w654804 (A.pl ℓ).T w914168 w287275 hBA (fun s => w544013 F b (s * b))
    (2 * F.w669257 / b)
  have hN2 : 1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) =
      ∑ t ∈ Finset.range (2 * F.w669257 / b), (B (2 * F.w669257 - t * b)).v857391 *
        (((2 * F.w669257 - t * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ) := by
    unfold w243430
    generalize (∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) = s
    rw [w531716 hb w457901, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have w472461 : ∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b =
      ∑ t ∈ Finset.range (2 * F.w669257 / b),
        ∑ v, F.w869371 ℓ v * w883580.v121985 ℓ (B (2 * F.w669257 - t * b)) (F.node v : ZMod ℓ) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, w531716 hb w457901]
  have hy : ∀ t ∈ Finset.range (2 * F.w669257 / b),
      0 ≤ ∑ v, F.w869371 ℓ v * w883580.v121985 ℓ (B (2 * F.w669257 - t * b)) (F.node v : ZMod ℓ) b := by
    intro t _
    refine Finset.sum_nonneg fun v _ => mul_nonneg ?_ (w883580.w866371 ℓ (hfin _) _ _)
    unfold w869371
    positivity
  have key : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (1 / 2 * w243430 F.w669257 b B * ∑ v, (padicValInt ℓ (F.w739387 v) : ℝ)) ≤
        A.w546686 ℓ F.v139598 (F.w255194 b B) +
          ENNReal.ofReal (∑ v, F.w869371 ℓ v * ∑ i ∈ w897269 F.w669257 b, w883580.v121985 ℓ (B i) (F.node v : ZMod ℓ) b) +
          ((2 * F.w669257 / b : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
    intro ε hε
    rw [hN2, w472461, ENNReal.ofReal_sum_of_nonneg hy]
    refine (w950794 _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun t => (A.pl ℓ).T.rel
        ((v113546 (A.pl ℓ).T (A.w199037 ℓ ((F.w255194 b B).map (w837720 ℚ F.v139598))) (fun s => w544013 F b (s * b)) t).map
          (w544013 F b (t * b)))
        ((v113546 (A.pl ℓ).T ((A.w199037 ℓ (F.w255194 b B)).map F.v139598) (fun s => w544013 F b (s * b)) t).map
          (w544013 F b (t * b))) +
        ENNReal.ofReal (∑ v, F.w869371 ℓ v * w883580.v121985 ℓ (B (2 * F.w669257 - t * b)) (F.node v : ZMod ℓ) b) +
        ENNReal.ofReal ε) fun t ht => ?_).trans ?_
    · have ht' := Finset.mem_range.1 ht
      obtain ⟨hR, -⟩ := w702475 F hb w457901 ht'
      have w521748 : b ≤ 2 * F.w669257 - t * b := by
        generalize t * b = u at hR ⊢
        omega
      obtain ⟨e, he⟩ := F.w650295 ℓ (hfin (2 * F.w669257 - t * b)) hb w521748 (Nat.sub_le _ _) hε
      refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      exact (w842836.w473026 _ (w778469 F ℓ hb w457901 B ht' e)).trans
        (w842836.w895721 _ (w068905 F ℓ hb w457901 hB hfin ht'))
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      exact add_le_add (add_le_add hsplit le_rfl) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hn : (0 : ℝ) ≤ ((2 * F.w669257 / b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hε : (0 : ℝ) < δ / ((2 * F.w669257 / b : ℕ) + 1) :=
    div_pos (by exact_mod_cast hδ) (by positivity)
  refine (key _ hε).trans (add_le_add le_rfl ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [δ.2]

end w831772

end w920300.w403676
