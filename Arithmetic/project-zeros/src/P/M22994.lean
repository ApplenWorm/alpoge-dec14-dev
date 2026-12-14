module

public import P.M11702
public import P.M12783
public import P.M40757
public import P.M37888
public import P.M07095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w139210
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w163465 (E : w541013 L) {m r r' q : ℕ} (h : E.v886155 m r q) (hr : r' ≤ r) : E.v886155 m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem w456043 (E : w541013 L) {m r q : ℕ} (h : E.v886155 m r q) : (q : ℝ) ≤ E.top := by
  have w053036 : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q w053036).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem w008985 (E : w541013 L) (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.w454603 f V ≤ E.v333875 f := by
  unfold w454603 v333875
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def w197837 (f : w263970 L) : w556548 L := fun τ j k => if k < f τ j then 1 else 0

theorem w196028 (E : w541013 L) (f : w263970 L) : E.w740982 (w197837 f) = E.v500975 f := by
  funext τ k μ
  unfold w740982 v500975 w197837
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem w870740 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w883580.w175431.w156876 _ _).trans (add_le_add le_rfl ih)

theorem w566013 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (∀ i, E.w323743 m (a i) (q i)) → (∀ i, w369767 (X i)) →
      w225675 (E.S.v040221 (E.w158919 a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := w184827.w798295 (L := L)
  obtain ⟨c₂, h₂⟩ := w184827.w850578 (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.w487912])
  have hi : ∀ i, w225675 (E.ℛ.w293067 (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← w920300.w379801.w704844.w659298 E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := w603083 (E.v153280 (a i) (q i) (X i))
    have w019326 : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [w920300.w379801.w704844.w659298 E.S]
  unfold w158919
  refine (w870740 _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem w804563 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : w131897 → w778835 E.w.D q') {q : ι → ℕ} (X : ∀ i, w131897 → w778835 E.w.D (q i)) (i : ι) (o : w131897)
    (h : E.v163401 r W o = E.w943211 G r X i o) : E.v163401 r' W o = E.w943211 G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [v163401, w943211, w909024, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem w802000 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (X' : ∀ i, w131897 → w778835 E.w.D (q' i)) (i : ι) (o : w131897)
    (h : ∀ j, G i j ≠ 0 → E.v163401 r (X j) o = E.v163401 r (X' j) o) : E.w943211 G r X i o = E.w943211 G r X' i o := by
  unfold w943211
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem w507768 {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = w818103 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold w818103 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem w654194 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (i : Option Empty) (ω : w131897) :
    E.w943211 1 r (fun _ : Option Empty => X) i ω = E.v163401 r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [w943211, Fintype.sum_option, hd]

theorem w709674 (E : w541013 L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : w225675 x ≤ N * (2 * E.Z ^ 2)) (hny : w225675 y' ≤ N * (2 * E.Z ^ 2))
    (h : w530770 x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : w530770 x y ≤ (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : w530770 x y ≤ w530770 x y' + C * ε := by
    have := abs_le.1 (w366186 x y y')
    nlinarith [w603083 x, dist_nonneg (x := y) (y := y')]
  have e2 : w530770 x y' ≤ w530770 x' y' + C * ε := by
    have h' := w366186 y' x x'
    rw [w044525 y' x, w044525 y' x'] at h'
    have := abs_le.1 h'
    nlinarith [w603083 y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have w180398 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc w530770 x y ≤ w530770 x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem w008366 (E : w541013 L) (k : ℕ) (hcR : k + 8 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.w654594.1.2.2.2.1
  have he0 := E.sc.w126749
  have w112515 : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.w229224 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.w229224 := by gcongr
      _ ≤ 1 := h3
  have w806963 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [w806963]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [w112515]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem w258166 (E : w541013 L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.v908082.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have hcard := w481474.w461517 E
  have w806963 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [w806963]
  have h1 : (E.v908082.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have w532320 : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.v908082.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.v908082.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.v908082.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) w532320.le)) (le_of_eq (mul_one _))

theorem w417064 (E : w541013 L) (f : w263970 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    w481474.w273061 E f A τ j ≤ f τ j := by
  simp only [w481474.w273061]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem w683339 (E : w541013 L) (f : w263970 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.w646443 ≤ j) : w481474.w273061 E f A τ j = 0 := by
  simp only [w481474.w273061]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end w920300.w541013.w139210

end
