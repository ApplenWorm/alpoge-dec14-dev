module
public import P.M21911
public import P.M09036
public import P.M00621
public import P.M44247
public import P.M42036
public import P.M37888
public import P.M70639

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903.w331343
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w954858 {E : w541013 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w920300.w379801.w704844.w156876 _ _).trans (add_le_add le_rfl ih)

theorem w513127 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem w337444 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r F → ∀ w823501 : ℕ, cF ≤ w823501 → ∀ (K : w901491 E m r F w823501) (j : Fin 2),
      ∀ (A : w131897 → w778835 E.w.D E.top), w369767 A →
      v780494 (fun ω => E.w.w623945 1 A ω ≠
        E.w.w623945 1 (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) ω) ≤ E.sc.τ / 4 →
      w530770 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) (K.g j • (E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        w530770 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm w677183 hmn hr w449104 hF w823501 _ K j A hA hpr
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hcR : k + 8 ≤ E.w229224 := hE.1
  have hc1 : 1 ≤ E.w229224 := by omega
  have w009678 : 2 ≤ E.w229224 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have w511746 : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ w081952 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hE.1))
  have hn : K.G.n = r := K.n_eq
  have w143865 : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have w630299 : w733139 E.w E.sc E.w229224 E.B m (E.v500975 (F r)) := by
    rw [← K.w954104 r hrn]; exact K.w050328 r hrn
  have w780477 : w668408 E.w E.sc m (K.G.M 0) := (K.adm 0 w143865).2
  have w679150 : w668408 E.w E.sc m E.top := K.M_eq ▸ w780477
  have w416294 : w369767 (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) :=
    w883580.Field.w865716.w792467 K.G (Nat.zero_le _)
  have w721042 := w416294.w205776 (K.g j)
  have w399197 : K.g j • E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) =
      E.v153280 (E.v500975 (F r)) (K.G.M 0) (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) := by
    simp only [w541013.v153280]
    rw [← w920300.w379801.w136935 E.S, E.ℛ.eqv w630299 w780477 (K.g j) _ w416294]
  rw [w399197]
  have w201158 : v780494 (fun o => E.w.w623945 1 A o ≠
      E.w.w623945 1 (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.w282656]
  have hd := w920300.v476373.w561136 E.ℛ hc1 w630299 w679150 w780477 hA w721042 w201158
  have hδ : dist (E.v153280 (E.v500975 (F r)) (K.G.M 0) (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)))
      (E.v153280 (E.v500975 (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (w920300.w379801.w704844.w167573 E.S _ _).trans hd
  have key := w062838 (x := E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) hδ
  have w638617 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.w982104)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans w511746)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply w513127 hx w404670.le
    nlinarith [mul_le_mul_of_nonneg_right w638617 w404670.le]
  have hny : w225675 (E.v153280 (E.v500975 (F r)) (K.G.M 0) (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [w541013.v153280]
    rw [w920300.w379801.w704844.w659298]
    exact hsq _ dist_nonneg (w920300.v476373.w353427 E.ℛ hc1 w009678 w630299 w780477 w721042)
  have w930892 : w225675 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) ≤ r * (2 * E.sc.T) := by
    rw [w920300.w379801.w704844.w659298]
    unfold w716325
    refine (w954858 (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, w225675 (E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.w990750 i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (w920300.v476373.w353427 E.ℛ hc1 w009678 (K.w050328 _ (Nat.sub_le _ _)) (K.adm i hi').1
        (w883580.Field.w865716.w603657.w790065 K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have w347094 : (r : ℝ) ≤ t ^ 3 := w449104.trans (pow_le_pow_left₀ (by linarith) w511746 3)
  have w404545 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ w857782
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have w522544 : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.w126749; positivity
  have w016352 : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ w857782
    nlinarith [mul_le_mul w404545 (mul_le_mul this w404545 zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : w225675 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) +
      2 * w225675 (E.v153280 (E.v500975 (F r)) (K.G.M 0) (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right w347094 (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ w857782 (by norm_num)
    linarith
  have hS0 : 0 ≤ w225675 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) +
      2 * w225675 (E.v153280 (E.v500975 (F r)) (K.G.M 0) (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) w522544
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have w728137 := hmul.trans h7.le
  have w806963 : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) w511746 k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w879478 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left w806963 (by positivity)
  linarith

end w920300.w185903.w331343

end
