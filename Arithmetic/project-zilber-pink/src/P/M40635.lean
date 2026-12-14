module
public import P.M85044
public import P.M71051
public import P.M92383
public import P.M55225
public import P.M83406
public import P.M08997
public import P.M01379
public import P.M49581
public import P.M68111
public import P.M66127
public import P.M50779

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field.w696189.w098341.w486722
open w357961 w903466 v767560

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w403604

theorem w869434 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (w904492.w781849 x e).map φ = w904492.w781849 (φ x.1, φ x.2) e := by
  ext i j
  simp [w904492.w781849, map_mul, map_pow]

theorem w279625 (q : v921748 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.v968609 X)
    (t : Matrix κ' κ (𝓞 L)) :
    w322504.w553964 (X.map (toF t)) - w322504.w553964 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.w683382 q).v918804 t X).toReal := by
  have hle := (h.res q).w738573 t X
  have hc := (h.res q).w817150 t X
  have hE : h.A.w752167 (v675756 h.ω t) (h.e κ X) ≠ ∞ := v746865.w537740 _ (h.w918207 _ hX)
  have w713276 : (h.w683382 q).v918804 t X ≠ ∞ := by
    have h1 := h.w981906 q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (v746865.w892656 (ℓ := q.1.P) hE) h1
  rw [← (h.res q).w884336 (X.map (toF t))]
  have heq : w322504.w553964 (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      w322504.w553964 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [w322504.w377411, w919496.rel, inf_eq_right.2 hle, w322504.w230914, w322504.w230914]
  rw [heq]
  exact ENNReal.toReal_mono w713276 hc

theorem w961055 {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.v968609 X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (v921748 L)) :
    ∑ q ∈ s, ((h.w683382 q).v918804 t X).toReal * h.w866283 q ≤
      h.A.v918804 (v675756 h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.w752167 (v675756 h.ω t) (h.e κ X) ≠ ∞ := v746865.w537740 _ (h.w918207 _ hX)
  have w423081 : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.w683382 q).v918804 t X).toReal ≤
      h.A.w884184 P (v675756 h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.w981906 P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have w713276 : h.A.w546686 P (v675756 h.ω t) (h.e κ X) ≠ ∞ := v746865.w892656 (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.w683382 q).v918804 t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top w713276 (le_trans (Finset.single_le_sum (f := fun q => (h.w683382 q).v918804 t X)
        (fun _ _ => bot_le) hq) h1)
    rw [v746865.w868590, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono w713276 h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have w220495 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.w884184 ℓ (v675756 h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [v746865.w868590]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.w683382 q).v918804 t X).toReal * h.w866283 q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.w683382 q).v918804 t X).toReal * h.w866283 q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.w683382 q).v918804 t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.w866283, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.w884184 P (v675756 h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact w423081 P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.w884184 P (v675756 h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.v918804 (v675756 h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (v746865.w337974 hE).sum_le_tsum _ (fun ℓ _ => w220495 ℓ)

theorem w930730 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have w788689 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have w886000 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have w463900 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [w886000]; exact Real.log_le_log (by positivity) hsq
  have w823810 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) w463900 w823810 (by positivity)

theorem w716618 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have w308160 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have w621878 : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg w621878 hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w308160 hn2) w621878
  have w211546 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right w211546 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have w747348 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have w583709 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have w993088 : 0 ≤ n * l := mul_nonneg (by linarith) w308160
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end w403604

namespace w403604

theorem w359762 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.w492462 → -h.w445346 (E.w977455 e e) ≤ w877549 h c E Hp := by
  obtain ⟨c1, hc1, w900903⟩ := w149857 h
  obtain ⟨c2, w009678, w477261⟩ := w302306 h
  obtain ⟨w915672, hc3, w152636⟩ := w773698 h
  refine ⟨c1 + c2 + 2 * max 1 w915672, by linarith [le_max_left (1 : ℝ) w915672],
    fun {k} E Hp hHp e he1 w441559 => ?_⟩
  have a1 := w900903 E e he1 w441559
  have a2 := w477261 E e he1 w441559
  have a3 := w152636 E e he1 w441559
  have hR : (0 : ℝ) ≤ 2 * (E.w492462 : ℝ) + 1 := by positivity
  have w560602 : (2 * (E.w492462 : ℝ) + 1) * -h.w445346 (E.w915440 e) ≤ (2 * (E.w492462 : ℝ) + 1) * w102631 h w915672 E :=
    mul_le_mul_of_nonneg_left a3 hR
  have w531508 := w602961 h (c := w915672) E hHp
  have w747348 := w065632 h hc1 E hHp
  have w583709 := w065632 h w009678 E hHp
  rw [← w468070, ← w468070]
  linarith

end w403604

theorem w039521 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.w555175 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.w492462 → ∀ s : Finset (v921748 L),
      ∑ q ∈ s, (w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) -
        w322504.w553964 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e))) * h.w866283 q ≤
        w877549 h c E Hp := by
  obtain ⟨w809109, w916902, hreg⟩ := w233020.w067184 h
  obtain ⟨w905775, w148024, hneg⟩ := w403604.w359762 h
  have w579870 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have w628739 : 0 ≤ Real.log w809109 := Real.log_nonneg w916902
  refine ⟨2 * Real.log w809109 + 8 * Real.log (Fintype.card h.D) + 10 + w905775, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 w441559 s => ?_⟩
  have hw : h.W.v968609 (E.w977455 e e) := (E.tov999155.w686196 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := w904492.w781849 p e
  have htF : (toF t : Matrix Unit (Fin e) L) = w904492.w781849 ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, w904492.w781849]
  have hcol : ∑ q ∈ s, (w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) -
        w322504.w553964 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.w977455 e e)).map (w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e))) * h.w866283 q ≤
      h.A.v918804 (v675756 h.ω t) (h.e (Fin e) (E.w977455 e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (w403604.w961055 h (E.w977455 e e) hw t s)
    have hwt : 0 ≤ h.w866283 q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have w733266 : t.map q.1.ι = w904492.w781849 (q.1.ι p.1, q.1.ι p.2) e := w403604.w869434 _ p e
    have hq := w403604.w279625 h q (E.w977455 e e) hw t
    rw [htF, w733266] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have w615317 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have w115161 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, w904492.w781849]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have w912555 := hreg t _ w115161
  have w128625 : 0 < w809109 * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have w573381 := h.toExt.w101234 (E.w977455 e e) hw t w128625 w912555
  rw [htF] at w573381
  have hk : h.W.v968609 (E.w977455 e e ⊓ (⊥ : h.W.M.Sub Unit).v663963 (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) :=
    v747052.v968609.inf hw (v747052.v968609.comap _ (v747052.v968609.bot _))
  have hK := h.toExt.w587097 _ hk
  have hI := h.toExt.w587097 _ (v747052.v968609.map (w904492.w781849 ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ w322504.w553964 (⊤ : h.W.M.Sub Unit) := w322504.w367611.monotone le_top
      _ = 1 := by rw [w322504.w038050, h.W.mass]; simp
  have w587115 : Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) = Real.log w809109 + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have w248166 : 0 ≤ Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) := by
    rw [w587115]; have := Real.log_nonneg w615317; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at w573381
  push_cast at w573381
  have w221876 : (0 : ℝ) ≤ E.w492462 := Nat.cast_nonneg _
  have w119855 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have w270717 : (e : ℝ) ≤ 2 * E.w492462 := by exact_mod_cast w441559
  have w112784 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, w045662⟩ := w403604.w930730 w270717 w112784 w221876 w119855
  have w575453 : w894435 (e + 1) ≤ 2 * ((E.w492462 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1))) := by
    unfold w894435; push_cast; exact w045662
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.w492462 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have w320912 : 0 ≤ Real.log Hp := Real.log_nonneg w615317
  have w832961 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.w492462 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem w320912
  have w107672 : w322504.w553964 ((E.w977455 e e).map (w904492.w781849 ((p.1 : L), (p.2 : L)) e)) *
      Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (w809109 * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg w248166
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.w492462 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) w579870
  have w844735 : Real.log w809109 + 2 * ((E.w492462 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.w492462 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.w492462 : ℝ) + 1)))) +
      4 * ((E.w492462 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      w877549 h (2 * Real.log w809109 + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [w974301]
    unfold v095923
    exact w403604.w716618 (by linarith) hℓ (w293266 h E) w628739 w579870 w320912
  have hX := hneg E Hp hHp e he1 w441559
  rw [← w468070]
  linarith [w587115]

end w883580.Field.w696189.w098341.w486722
