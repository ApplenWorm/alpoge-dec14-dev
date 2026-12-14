module
public import P.M21911
public import P.M09036
public import P.M80840
public import P.M89077
public import P.M21962
public import P.M37888
public import P.M69489
public import P.M14346
public import P.M70639
public import P.M10850
public import P.M98436
public import P.M24775
public import P.M00621
public import P.M11952
public import P.M17259

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w185903.w400317
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w804125 {w : v690086.w178017 L} {G : w865716 (w.v072991 1) w.w809109} {c c' : ℕ} {sc : w816080} {g : w566519} {p₀ : v921748 L}
    {w501155 : ℕ → (L ≃ₐ[ℚ] L)} (hc : c ≤ c') (h : w947575 w G c' sc g p₀ w501155) : w947575 w G c sc g p₀ w501155 := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  obtain ⟨⟨⟨⟨he, w665466⟩, hW⟩, w144036⟩, h2, h3, h4, h5, w911673, h7, w376869, w004267, w754179⟩ := h
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  refine ⟨⟨⟨⟨le_trans he ?_, w665466⟩, w386538.w635123 hW hT hc⟩, w883580.Field.v690086.w178017.w819806.w635123 w w144036 hT hc⟩,
    h2, h3, h4, h5, le_trans (pow_le_pow_right₀ hT hc) w911673, h7, w376869, ?_, w754179⟩
  · exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 hc) (pow_nonneg sc.w625194 _)) w004267

theorem w825819 {h : v166225 L} {cp : v916385 h.toExt} {p : v921748 L} (S : w379801 h cp p) {y y' : h.W.M.F}
    (hy : y.v463997 = 0) (hy' : y'.v463997 = 0) {t₀ : ℝ≥0} (ht : 0 < t₀) {w : ℝ}
    (hw : dist (S.v885041 (t₀ • y)) (S.v885041 (t₀ • y')) ≤ w) :
    dist (S.v040221 y) (S.v040221 y') ^ 2 ≤ (w225675 y + w225675 y') * (w + 2) / t₀ := by
  have h1 := w920300.w379801.w944629 S.res hy hy' ht hw
  have h2 := w920300.w379801.w944629 S.res hy' hy ht (w := w) (by rw [dist_comm]; exact hw)
  have h3 : dist (S.v040221 y) (S.v040221 y') = dist (S.v040221 y') (S.v040221 y) := dist_comm _ _
  have e : (w225675 y + w225675 y') * (w + 2) / (t₀ : ℝ) =
      (2 * w225675 y * (w + 2) / t₀ + 2 * w225675 y' * (w + 2) / t₀) / 2 := by ring
  change dist (S.v040221 y) (S.v040221 y') ^ 2 ≤ w225675 y' ^ 2 - w225675 y ^ 2 + 2 * w225675 y * (w + 2) / t₀ at h1
  change dist (S.v040221 y') (S.v040221 y) ^ 2 ≤ w225675 y ^ 2 - w225675 y' ^ 2 + 2 * w225675 y' * (w + 2) / t₀ at h2
  rw [e]; rw [← h3] at h2; linarith

theorem w289861 {X : Type} [MetricSpace X] [w903466 X] [MulAction w328301 X] [IsIsometricSMul w328301 X] (g : w328301)
    (a b : X) (ha : w225675 (g⁻¹ • a) = w225675 a) (hb : w225675 (g • b) = w225675 b) : w530770 (g⁻¹ • a) b = w530770 a (g • b) := by
  have hd : dist (g⁻¹ • a) b = dist a (g • b) := by
    rw [← dist_smul g (g⁻¹ • a) b, smul_inv_smul]
  unfold w530770; rw [ha, hb, hd]

theorem w439756 (k : ℕ) {Z T n e β x x' w : ℝ} (w512847 : 100 ≤ Z) (hT : Z ^ (2 * k + 20) ≤ T) (w143865 : 0 ≤ n)
    (hn : n ≤ Z ^ 3) (he0 : 0 ≤ e) (he : e ≤ 1 / T) (hβ : T ≤ β) (hx0 : 0 ≤ x) (hx : x ≤ Z ^ 4) (w961844 : 0 ≤ x')
    (hx' : x' ≤ Z ^ 4) (hw0 : 0 ≤ w) (hw : w ≤ 2 * n * β / T + 20 * n * e * β) :
    (x + x') * (w + 2) / β ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
  have w081952 : (1 : ℝ) ≤ Z := by linarith
  have w019127 : (0 : ℝ) < Z := by linarith
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w814361 : 0 < β := lt_of_lt_of_le w404670 hβ
  have w934531 : (1 : ℝ) ≤ Z ^ 3 := one_le_pow₀ w081952
  have hq : (w + 2) / β ≤ 24 * Z ^ 3 / T := by
    rw [div_le_div_iff₀ w814361 w404670]
    have h1 : w * T ≤ 2 * n * β + 20 * n * e * β * T := by
      calc w * T ≤ (2 * n * β / T + 20 * n * e * β) * T := mul_le_mul_of_nonneg_right hw w404670.le
        _ = 2 * n * β + 20 * n * e * β * T := by rw [add_mul, div_mul_cancel₀ _ w404670.ne']
    have h2 : e * T ≤ 1 := (le_div_iff₀ w404670).1 he
    have h3 : n * β * (e * T) ≤ n * β * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg w143865 w814361.le)
    have h5 : n * β ≤ Z ^ 3 * β := mul_le_mul_of_nonneg_right hn w814361.le
    have w911673 : β ≤ Z ^ 3 * β := le_mul_of_one_le_left w814361.le w934531
    nlinarith
  have w310665 : (48 : ℝ) ≤ Z ^ 3 := by
    have : (100 : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by norm_num) w512847 3
    norm_num at this; linarith
  calc (x + x') * (w + 2) / β = (x + x') * ((w + 2) / β) := mul_div_assoc _ _ _
    _ ≤ (2 * Z ^ 4) * (24 * Z ^ 3 / T) :=
        mul_le_mul (by linarith) hq (div_nonneg (by linarith) w814361.le) (by positivity)
    _ = 48 * Z ^ 7 / T := by ring
    _ ≤ ((Z ^ (k + 5))⁻¹) ^ 2 := by
        rw [div_le_iff₀ w404670, inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 48 * Z ^ 7 * Z ^ ((k + 5) * 2) = 48 * Z ^ (2 * k + 17) := by ring
          _ ≤ Z ^ 3 * Z ^ (2 * k + 17) := mul_le_mul_of_nonneg_right w310665 (by positivity)
          _ = Z ^ (2 * k + 20) := by ring
          _ ≤ T := hT

theorem w583681 (k : ℕ) {Z δ a b : ℝ} (w512847 : 100 ≤ Z) (hδ : δ = (Z ^ (k + 5))⁻¹) (ha0 : 0 ≤ a) (ha : a ≤ Z)
    (w055743 : 0 ≤ b) (hb : b ≤ Z ^ 4) : (2 * δ) * (a + 2 * b + 2 * δ) ≤ (Z ^ k)⁻¹ / 3 := by
  have w081952 : (1 : ℝ) ≤ Z := by linarith
  have w019127 : (0 : ℝ) < Z := by linarith
  rw [hδ, pow_add, mul_inv]
  set u := (Z ^ k)⁻¹ with hu
  set v := (Z ^ 5)⁻¹ with w573381
  have hu0 : 0 < u := by positivity
  have w961853 : 0 < v := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have hv1 : v ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w081952)
  have w577314 : u * v ≤ 1 := mul_le_one₀ hu1 w961853.le hv1
  have w019326 : Z ≤ Z ^ 4 := le_self_pow₀ w081952 (by norm_num)
  have h2 : (2 : ℝ) ≤ Z ^ 4 := le_trans (by linarith) w019326
  have hs : a + 2 * b + 2 * (u * v) ≤ 4 * Z ^ 4 := by linarith
  have w496698 : v * Z ^ 5 = 1 := inv_mul_cancel₀ (by positivity)
  have w334929 : v * Z ^ 4 * Z = 1 := by rw [← w496698]; ring
  have w713269 : 0 ≤ v * Z ^ 4 := by positivity
  have w667618 : v * Z ^ 4 ≤ 1 / 100 := by nlinarith [mul_nonneg w713269 (sub_nonneg.2 w512847)]
  calc 2 * (u * v) * (a + 2 * b + 2 * (u * v)) ≤ 2 * (u * v) * (4 * Z ^ 4) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 8 * u * (v * Z ^ 4) := by ring
    _ ≤ 8 * u * (1 / 100) := mul_le_mul_of_nonneg_left w667618 (by positivity)
    _ ≤ u / 3 := by linarith

end w920300.w185903.w400317

namespace w920300.w185903.w400317
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w865629 {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ t ^ 2) : x ≤ t := by
  nlinarith

theorem w728627 {E : w541013 L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w920300.w379801.w704844.w156876 _ _).trans (add_le_add le_rfl ih)

theorem w253530 {E : w541013 L} (n : ℕ) (u : ℕ → E.w.W.M.F) {Z : ℝ}
    (hu : ∀ k < n, w225675 (u k) ≤ Z) : w225675 (w381257 (Finset.range n) u) ≤ n * Z := by
  refine (w728627 _ _).trans ?_
  have := Finset.sum_le_card_nsmul (Finset.range n) (fun k => w225675 (u k)) Z
    (fun k hk => hu k (Finset.mem_range.mp hk))
  simpa [Finset.card_range, nsmul_eq_mul] using this

theorem w477248 (E : w541013 L) (g : w328301) (x : E.w.W.M.F) : w225675 (g • E.S.v040221 x) = w225675 (E.S.v040221 x) := by
  rw [← w920300.w379801.w136935 (S := E.S) g x, w920300.w379801.w704844.w659298, w920300.w379801.w704844.w659298,
    w883580.Field.v690086.w993584.w022412.w336399.w358143]

end w920300.w185903.w400317

namespace w920300.w185903.w331343
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v705012

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w506257 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (F : ℕ → w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.v524605 m r F → ∀ w823501 : ℕ, cF ≤ w823501 → ∀ (K : w901491 E m r F w823501) (j : Fin 2),
      w530770 (E.S.v040221 (w854494 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω))) - (E.Z ^ k)⁻¹ / 3 ≤ w530770 (E.S.v040221 (w716325 E.ℛ K.G K.C.w740982)) (K.g j • (E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)))) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := w920300.v705012.w851361 hH
  obtain ⟨w246440, hb⟩ := w920300.v705012.w835324 (L := L) c₀
  obtain ⟨cs, hs⟩ := w920300.v705012.w159415 (L := L) c₀
  obtain ⟨cn, hn⟩ := w541013.w776504 (L := L)
  refine ⟨max cn (2 * k + 20), max w246440 cs, ?_⟩
  intro E hE m r F hm1 w677183 hmn hr1 w449104 hch w823501 hcF K j
  have w052936 := hn E (hE.mono (le_max_left _ _))
  have w034648 := hE.mono (le_max_right _ _)
  have hZT : E.Z ^ (2 * k + 20) ≤ E.sc.T := w034648.2.1
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w813904 : E.sc.T ≤ E.g.β := by
    have h1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
    exact (le_self_pow₀ w857782 (by omega)).trans E.w654594.1.2.2.2.1
  have w814361 : 0 < E.g.β := E.g.w751549
  have hnr : (K.G.n : ℝ) ≤ E.Z ^ 3 := by rw [K.n_eq]; exact w449104
  have w143865 : (0 : ℝ) ≤ K.G.n := Nat.cast_nonneg _
  have w408410 : ∀ i ≤ K.G.n, w354910.w662836 E.g m (K.C.w740982 i) := by
    intro i hi
    rw [K.w954104 i hi]
    have hir : i ≤ r := K.n_eq ▸ hi
    exact w920300.w094313.w918175 E ⟨F, ⟨hch.1, fun j hj => hch.2.1 j (by omega),
      fun j hj => hch.2.2 j (by omega)⟩, rfl⟩
  have hXm : ∀ i < K.G.n, (E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.w990750 i) (K.G.X i)).v463997 = 0 ∧
      w225675 (E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.w990750 i) (K.G.X i)) ≤ E.Z := by
    intro i hi
    have hu := w883580.Field.w865716.w667124.w442095.w790065 K.G hi
    have ht := K.w050328 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).1
    refine ⟨w521195.v463997 (E.ℛ.w252960 _ ht ha hu), w400317.w865629 (w603083 _) w019127 ?_⟩
    exact w052936 m _ _ _ ⟨hm1, hmn, w677183, w408410 _ (Nat.sub_le _ _), ha⟩ hu
  have w536209 : ∀ i < K.G.n, (E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.M i)
      (fun ω => w909024 (E.w.v072991 1) (K.G.M i) (K.G.w641148 i ω))).v463997 = 0 ∧
      w225675 (E.ℛ.w293067 (K.C.w740982 (K.G.n - i)) (K.G.M i) (fun ω => w909024 (E.w.v072991 1) (K.G.M i) (K.G.w641148 i ω))) ≤ E.Z := by
    intro i hi
    have hu := K.G.w792467 hi.le
    have ht := K.w050328 (K.G.n - i) (Nat.sub_le _ _)
    have ha := (K.adm i hi).2
    refine ⟨w521195.v463997 (E.ℛ.w252960 _ ht ha hu), w400317.w865629 (w603083 _) w019127 ?_⟩
    exact w052936 m _ _ _ ⟨hm1, hmn, w677183, w408410 _ (Nat.sub_le _ _), ha⟩ hu
  set X := w716325 E.ℛ K.G K.C.w740982 with w836095
  set w269095 := w854494 E.ℛ K.G K.C.w740982 with w332491
  set w253539 := E.v153280 (E.v500975 (F r)) (K.G.M 0) (fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) with hy0
  have w966046 : X.v463997 = 0 := w883580.Field.v690086.w178017.w648343 E.w _ _ fun i hi => (hXm i (Finset.mem_range.mp hi)).1
  have hB0 : w269095.v463997 = 0 := w883580.Field.v690086.w178017.w648343 E.w _ _ fun i hi => (w536209 i (Finset.mem_range.mp hi)).1
  have w876650 : w225675 X ≤ E.Z ^ 4 := by
    refine (w400317.w253530 (E := E) _ _ fun i hi => (hXm i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr w019127
      _ = E.Z ^ 4 := by ring
  have w109975 : w225675 w269095 ≤ E.Z ^ 4 := by
    refine (w400317.w253530 (E := E) _ _ fun i hi => (w536209 i hi).2).trans ?_
    calc (K.G.n : ℝ) * E.Z ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_right hnr w019127
      _ = E.Z ^ 4 := by ring
  have w810019 : w225675 w253539 ≤ E.Z := by
    have hr0 : 0 < K.G.n := by rw [K.n_eq]; omega
    have hu := K.G.w792467 (Nat.zero_le K.G.n)
    have ha := (K.adm 0 hr0).2
    rw [hy0, w541013.v153280, w920300.w379801.w704844.w659298]
    refine w400317.w865629 (w603083 _) w019127 ?_
    exact w052936 m _ _ _ ⟨hm1, hmn, w677183, w920300.w094313.w918175 E ⟨F, hch, rfl⟩, ha⟩ hu
  have hfb := w400317.w804125 (le_trans (le_max_left _ _) hcF) K.w117456
  have w596599 := w400317.w804125 (le_trans (le_max_right _ _) hcF) K.w117456
  have w619423 := hb E.w E.cp E.p E.S E.sc E.g K.w501155 K.G m K.C E.w229224 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) hfb
    K.w050328 K.adm
  have w800729 := hs E.w E.cp E.p E.S E.sc E.g K.w501155 K.G m K.C E.w229224 E.B E.ℛ hm1 hmn (hc₀ E.w E.cp E.p E.S) w596599
    K.w050328 K.adm (K.G.w007812 j.1) (Or.inr ⟨j.1, by rw [K.w747782]; exact j.2, rfl⟩) (K.g j) (K.mv j)
  have w846707 : 0 < E.g.β.toNNReal := Real.toNNReal_pos.2 w814361
  have hc0 : ((E.g.β.toNNReal : ℝ≥0) : ℝ) = E.g.β := Real.coe_toNNReal _ w814361.le
  have he0 : 0 ≤ E.sc.e := E.sc.w126749.le
  have he1 : E.sc.e ≤ 1 / E.sc.T := E.sc.w174030
  have w503105 : 0 ≤ 2 * (K.G.n : ℝ) * E.g.β / E.sc.T + 20 * K.G.n * E.sc.e * E.g.β := by positivity
  set δ : ℝ := (E.Z ^ (k + 5))⁻¹ with hδ
  have w522544 : 0 ≤ δ := by positivity
  have w110546 : dist (E.S.v040221 X) (E.S.v040221 w269095) ≤ δ := by
    have h := w400317.w825819 E.S w966046 hB0 w846707 (w := K.G.n * E.g.β / E.sc.T) (by rw [dist_comm]; exact w619423)
    rw [hc0] at h
    refine w400317.w865629 dist_nonneg w522544 (h.trans ?_)
    refine w400317.w439756 k w512847 hZT w143865 hnr he0 he1 w813904 (w603083 _) w876650 (w603083 _) w109975 (by positivity) ?_
    have : 0 ≤ 20 * (K.G.n : ℝ) * E.sc.e * E.g.β := by positivity
    have : (K.G.n : ℝ) * E.g.β / E.sc.T ≤ 2 * K.G.n * E.g.β / E.sc.T := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith
    linarith
  have w469865 : dist (E.S.v040221 (K.g j • X)) (E.S.v040221 X) ≤ δ := by
    have hm' : (K.g j • X).v463997 = 0 := (E.w.W.w882102 (K.g j) X).trans w966046
    have h := w400317.w825819 E.S hm' w966046 w846707 w800729
    rw [hc0, w883580.Field.v690086.w993584.w022412.w336399.w358143] at h
    refine w400317.w865629 dist_nonneg w522544 (h.trans ?_)
    exact w400317.w439756 k w512847 hZT w143865 hnr he0 he1 w813904 (w603083 _) w876650 (w603083 _) w876650 w503105 le_rfl
  have hΦ : dist (E.S.v040221 w269095) ((K.g j)⁻¹ • E.S.v040221 X) ≤ 2 * δ := by
    have e1 : dist (E.S.v040221 X) ((K.g j)⁻¹ • E.S.v040221 X) = dist (E.S.v040221 (K.g j • X)) (E.S.v040221 X) := by
      rw [← dist_smul (K.g j) (E.S.v040221 X) ((K.g j)⁻¹ • E.S.v040221 X), smul_inv_smul,
        w920300.w379801.w136935 (S := E.S)]
    calc dist (E.S.v040221 w269095) ((K.g j)⁻¹ • E.S.v040221 X)
        ≤ dist (E.S.v040221 w269095) (E.S.v040221 X) + dist (E.S.v040221 X) ((K.g j)⁻¹ • E.S.v040221 X) := dist_triangle _ _ _
      _ ≤ δ + δ := by rw [e1, dist_comm]; exact add_le_add w110546 w469865
      _ = 2 * δ := by ring
  have hip := w468930 (Φ := (K.g j)⁻¹ • E.S.v040221 X) (Φ' := E.S.v040221 w269095) (y := w253539) (y' := w253539) (δ₂ := 0)
    (G := w530770 (E.S.v040221 w269095) w253539) (ε := 0) hΦ (by simp) (by simp)
  have heq : w530770 ((K.g j)⁻¹ • E.S.v040221 X) w253539 = w530770 (E.S.v040221 X) (K.g j • w253539) :=
    w400317.w289861 (K.g j) _ _ (w400317.w477248 E _ _) (w400317.w477248 E _ _)
  have w032394 := w400317.w583681 k (a := w225675 w253539) (b := w225675 (E.S.v040221 w269095)) w512847 hδ (w603083 w253539) w810019 (w603083 _)
    (by rw [w920300.w379801.w704844.w659298]; exact w109975)
  rw [heq] at hip
  linarith [hip, w032394]

end w920300.w185903.w331343

end
