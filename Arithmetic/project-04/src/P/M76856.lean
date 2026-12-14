module
public import P.M00107
public import P.M52933
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230
open w911961


section Value
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w557432 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold v294081.val
  simp only [ha, ↓reduceDIte]

private theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem v854966 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [w557432 z ha, w557432 z hc, w557432 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem v939105 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [w557432 z ha, w557432 z hc, w557432 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

private theorem w427006 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, w557432 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (w557432 z (hf i)).symm

end Value

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

private theorem v544192 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem w616715 {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem w589636 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem w221488 (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.w965591 u * ∏ i, u i = v511422 P.w107538 u := by
  have h : (Matrix.of fun i j => P.w107538 j (u i)) = Matrix.of fun i j => u i * (P.w107538 j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.w107538 j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [v511422, h, h', Pair.w965591, mul_comm]

theorem w301857 : w911961 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz w700477
  obtain ⟨w261015, w172889, hsum, hbs, w082701, w800729⟩ := v818318 hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have w618864 : g ≤ g₁ := hG.1.w016201 3 g
  have w624352 : G g₁ ≤ G' g := by omega
  have hgen : w845992 (G g₁) (w328027 P T hP.2.1).y z := fun f hf =>
    hz f ((show w854558 (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans w624352, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) w624352)⟩, hH.2.2⟩)
  have w966116 : ∀ j, w.norm (z.val (t j)) ≤ w.bound (v038148 g₁) := fun j =>
    (w700477 j).trans (w616715 hL w (by simpa [v038148] using Nat.factorial_dvd_factorial w618864))
  obtain ⟨I, hI⟩ := hT (w328027 P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ w261015 w172889 hO F z w hgen w966116
  set J := v511422 P.w107538 (t ∘ I) with w513829
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have w239942 := (hL F).1 w
  have w667311 := (hL F).2.1 w
  have w203463 : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (w082701 j)
  have w817069 : J ∈ z.A := hz _ (w800729 I ∅).2.1
  have w841186 : 1 ≤ w.bound (v038148 (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← v939105 z w203463 w817069]
    exact hI
  have w171114 : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((w239942 0 0).2.2.2.1).2 rfl, mul_zero] at w841186
    exact absurd w841186 (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul w171114
  have w632629 : J ≠ 0 := fun h0 => hzJ (by rw [h0, v767216])
  have w846707 : ∀ i, t (I i) ≠ 0 := fun i h0 => w632629 (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have w826553 : P.w965591 (t ∘ I) ∈ z.A := by
    have h := (w800729 I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have w728137 : z.val J = z.val (P.w965591 (t ∘ I)) * ∏ i, y i := by
      have w840784 : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [w513829, ← w221488 P (t ∘ I) w846707, v939105 z w826553 w840784,
        w427006 z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [w728137] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := w083346 hL w y (z.val J) (z.val b) (v038148 g) (v038148 (G g₁))
    (fun i => w700477 (I i)) hy0 w841186
  set u := shift t I S with hu
  have w598513 : ∀ i, u i ∈ z.A := fun i => hz _ ((w800729 I S).1 i)
  have w107972 : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [v854966 z z.A.one_mem (htA _), v511997]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := w107972 i
    rw [h0, v767216] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have w083319 : v511422 P.w107538 u = J := by
    rw [w513829, v511422, v511422]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have w036682 : P.w965591 u * ∏ i, u i = J := (w221488 P u hu0).trans w083319
  have w823810 : P.w965591 u ≠ 0 := fun h0 => w632629 (by rw [← w036682, h0, zero_mul])
  have w499422 : P.w965591 u ∈ z.A := hz _ (w800729 I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [w107972 i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have w528415 : z.val (P.w965591 u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← w427006 z _ w598513, ← v939105 z w499422 (z.A.prod_mem fun i _ => w598513 i), w036682]
  have hnorm : w.norm (z.val (P.w965591 u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [w528415, div_eq_mul_inv, (w239942 _ _).1, (w239942 _ 0).2.1, v544192 hL w, ← div_eq_mul_inv]
    simp only [w107972]
  have w462311 : w625083 w (z.val ∘ u) = w625083 w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext w107972
  have hdvd : ((v038148 g ^ (P.n + 1) * v038148 (G g₁) : ℕ+) : ℕ) ∣ (v038148 (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [v038148, PNat.mk_coe]
    refine (mul_dvd_mul_right (w589636 g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (v038148 g ^ (P.n + 1) * v038148 (G g₁))) ≤
      Real.log (w.bound (v038148 (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (w667311 _ 1).1) (w616715 hL w hdvd)
  refine ⟨u, (w800729 I S).1, w823810, ?_⟩
  rw [hnorm, w462311]
  linarith

end w439130.v875870
