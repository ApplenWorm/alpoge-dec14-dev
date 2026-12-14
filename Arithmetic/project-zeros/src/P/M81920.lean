module
public import P.M42866
public import P.M03310
public import P.M91504
public import P.M75290
public import P.M00967
public import P.M42036
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w975569
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w349125 (E : w541013 L) (K : ℕ) (hE : E.v364617 (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hcR : K + 2 ≤ E.w229224 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.w229224 = E.sc.T ^ (E.w229224 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.w229224 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos w081952) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem w327150 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → w131897 → w778835 E.w.D Q) (h : E.w295295 W) : E.w295295 (fun j : ν => W (some j)) := by
  let f : (Option ν → w778835 E.w.D Q) →+ (ν → w778835 E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact w357961.w080701.w369767.comp h (f := fun x j => x (some j)) (w357961.w080701.w904530 f hf)

theorem w264627 (E : w541013 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → w131897 → w778835 E.w.D Q) (h : E.w295295 W) (i : ν) : w369767 (W i) :=
  w357961.w080701.w369767.comp h (f := fun x => x i)
    (w357961.w080701.w904530 (Pi.evalAddMonoidHom (fun _ : ν => w778835 E.w.D Q) i) (Function.surjective_eval i))

theorem w305471 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → w131897 → w778835 E.w.D E.top, E.w295295 W →
    (∀ j, v780494 (fun ω => E.v163401 (2 * F.r) (E.w947723 F.X (F.w220291 j)) ω ≠ E.v163401 (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.v040221 (F.w351293 w))
        (E.S.v040221 (E.w158919 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := w920300.w541013.w921954 hH κ (k + 2)
  obtain ⟨c2, h2⟩ := w920300.w541013.w909278 (L := L) κ (k + 2)
  obtain ⟨w915672, h3⟩ := w920300.w541013.w641658 (L := L)
  obtain ⟨w905775, h4⟩ := w920300.w541013.w230596 hH (k + κ + 2)
  refine ⟨c1 + c2 + w915672 + w905775 + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : E.Z ≠ 0 := by positivity
  have w830740 : 1 ≤ E.w229224 := by have := hE.1; omega
  obtain ⟨w604799, w910240, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.w323743 F.m F.c E.top := w604799 F.c (by simp) E.top (by simp)
  have w192477 : ∀ j, w j ≤ 1 := fun j => hw j
  have w705864 : ∀ j, E.w323743 F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, w920300.w541013.w122085 hct.2.2.2.1 (w192477 j), hct.2.2.2.2⟩
  have w475643 : E.w323743 F.m 0 E.top := by
    have h0 : (0 : w354910 L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, w920300.w541013.w122085 hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have w123776 : ∀ {a : w354910 L} {q : ℕ}, E.w323743 F.m a q → w733139 E.w E.sc E.w229224 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.w654594, E.w989337, h.2.2.2.1⟩
  set a : Option (Fin F.M) → w354910 L := fun i => i.elim 0 fun j => w j • F.c with ha
  have w348448 : ∀ i, E.w323743 F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact w475643
    | some j => exact w705864 j
  have w603770 : ∀ i, w369767 (W i) := w264627 E W hW
  have hsplit : E.w158919 a (fun _ => E.top) W =
      E.w158919 (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := w920300.v476373.w352778 (w := E.w) (X := W) hW (fun i => E.ℛ.w293067 (a i) E.top (W i))
      (fun i => E.ℛ.w252960 (W i) (w123776 (w348448 i)) (w348448 i).2.2.2.2 (w603770 i))
      (fun i => E.ℛ.fix (W i) (w123776 (w348448 i)) (w348448 i).2.2.2.2 (w603770 i))
    have hz : E.ℛ.w293067 (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show w381257 Finset.univ (fun i => E.ℛ.w293067 (a i) E.top (W i)) = _
    rw [hb, hz, w903466.w305512]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => w705864 j) (w327150 E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ δ := w349125 E (k + κ + 2) (hE.mono (by omega))
  have w561876 := (h4 E (hE.mono (by omega)) F).1
  have w220495 : ∀ j, dist (w j • E.S.v040221 (F.w292559 j)) (E.v153280 (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have w110546 : dist (E.v153280 F.c F.q (E.w947723 F.X (F.w220291 j))) (E.v153280 F.c E.top (W (some j))) ≤ δ :=
      w561876 F.q E.top (E.w947723 F.X (F.w220291 j)) (W (some j)) (w910240 F.q (by simp)) (w910240 E.top (by simp))
        ((w920300.w541013.w180326 F).2.2.1 j) (w603770 (some j)) (hres j)
    have w469865 : dist (E.S.v040221 (E.ℛ.w293067 (w j • F.c) E.top (W (some j))))
        (E.S.v040221 (w j • E.ℛ.w293067 F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (w920300.w379801.w704844.w167573 E.S _ _).trans
        (w920300.v476373.v638665 E.ℛ (w192477 j) w830740 (w123776 hct) (w123776 (w705864 j)) hct.2.2.2.2 (w603770 (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w192477 j
    calc dist (w j • E.S.v040221 (F.w292559 j)) (E.v153280 (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.v040221 (F.w292559 j)) (E.S.v040221 (w j • E.ℛ.w293067 F.c E.top (W (some j)))) +
          dist (E.S.v040221 (w j • E.ℛ.w293067 F.c E.top (W (some j)))) (E.v153280 (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [w920300.w379801.w704844.w048352, w903466.w889043]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans w110546
        · rw [dist_comm]
          exact w469865.trans w251178
  have hmid : dist (w381257 Finset.univ fun j => w j • E.S.v040221 (F.w292559 j))
      (w381257 Finset.univ fun j => E.v153280 (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (w920300.w541013.v024065.w765001 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => w220495 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have w472162 : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, w472162]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have w217862 : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have w864785 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have w532320 : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [w217862]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left w864785 w532320
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.v040221 (F.w351293 w)) (E.S.v040221 (E.w158919 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.v040221 (F.w351293 w)) (w381257 Finset.univ fun j => w j • E.S.v040221 (F.w292559 j)) +
        dist (w381257 Finset.univ fun j => w j • E.S.v040221 (F.w292559 j))
          (w381257 Finset.univ fun j => E.v153280 (w j • F.c) E.top (W (some j))) +
        dist (w381257 Finset.univ fun j => E.v153280 (w j • F.c) E.top (W (some j)))
          (E.S.v040221 (E.w158919 (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end w920300.w541013.w975569

end
