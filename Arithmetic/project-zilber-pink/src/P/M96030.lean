module
public import P.M95510
public import P.M30483
public import P.M44762
public import P.M12591
public import P.M05796
public import P.M47719
public import P.M24400
public import P.M70737
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

set_option maxHeartbeats 800000 in
theorem w515271 {sc : w816080} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (w070144 : w.v753664 sc.ω S sc.n s β q B e') (J : ∀ α, w.w514595 sc β (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, w849085 sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.w521941 (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ v918804 S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (w681963 : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) (hc : w.w809109 ≤ sc.T)
    (X : ∀ α, w131897 → w778835 w.D (q α)) (hX : w369767 (fun o α => X α o)) :
    w.v090508 (w.v377735 J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have w128625 : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w128625
  have he0 : 0 < sc.e := sc.w126749
  have hT : 100 ≤ sc.T := sc.w487912
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 := w251178.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left w251178 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.w935568
  have w729139 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.w935568
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.w840497
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w344235 : w.w809109 ≤ sc.G := hc.trans sc.w935568
  have w382075 : (Fintype.card w.D : ℝ) ≤ sc.G := hdc.trans w344235
  have hc0 : 0 ≤ w.w809109 := by linarith
  have w111153 : ∀ α, w369767 (X α) := fun α => (w834876.mp hX).1 α
  have hIn : w.w231743 sc.ω := (J (Classical.arbitrary σ)).w131364
  obtain ⟨y, f, hy, w029106, hfm, hfy⟩ := w070144 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (w029106 P)) hfm
  set I : ℝ := N * sc.G + w.w809109 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) with w414730
  have hI : sc.e * I ≤ sc.G ^ 7 := w976314.v050269 hG he0 he1 hN1 w729139 hc0 w344235
  have hI0 : 0 ≤ I := by
    have hq : 1 ≤ 2 * (N * (sc.G + 2)) / sc.e := by
      rw [le_div_iff₀ he0]; nlinarith
    have := Real.log_nonneg hq
    positivity
  obtain ⟨w595570, hcomm⟩ := w.w250156 Finset.univ (N := N) le_rfl w128625
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω hIn (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => ((J α).w252960 _ (w111153 α)).v463997) (fun α _ => (J α).approx _ (w111153 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (w976314.w504294 hG he0 he1 hN1 w729139 sc.w659948 (by linarith) w382075 hI0 hI)
  simp only [one_smul] at w595570 hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.w654244
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have w922698 : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.w899016 P₀ hP₀
    have w463900 : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := v052466.w943466 sc.ω w029106 (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := v052466.w600634 sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (w111153 α))
  have w869096 : sc.ω.w953472 (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.v040221 P y) (w.v040221 P (w.v377735 J X)) ≤ η := by
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, w599502⟩, w860387⟩
    have hSp : P ∈ w.w467740 := hIn (Finset.mem_coe.mpr hP)
    have w134757 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have w597482 : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) w768970
    have w773064 : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
      have h2 := (J α).hat
      have h3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (pow_nonneg w597482 _) w110546
      linarith
    have w190203 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := w773064 α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [w190203 α, sc.w282656]
      exact_mod_cast h'
    obtain ⟨E, w904687, w455779⟩ := w177933 w (β := β) hX hSp (n := sc.n) hm
    have w430404 : ∀ α, v780494 (fun o => E α o ≠ w.w293067 P sc.n (w136914 (w.v072991 β) (X α o))) ≤ sc.τ := fun α => by
      refine (w455779 α).trans ?_
      rw [div_le_iff₀ (w190203 α)]
      push_cast
      nlinarith [w773064 α, sc.w282656, w190203 α]
    have w644620 : w.w098394 P sc.n (v918804 S) E (fun α o => w136914 (w.v072991 β) (X α o)) :=
      ⟨w904687, fun α => (w430404 α).trans hτ⟩
    have hIs : ∀ α, w.w625872 P sc.n sc.τ (E α) (fun o => w136914 (w.v072991 β) (X α o)) :=
      fun α => ⟨(w834876.mp w904687).1 α, w430404 α⟩
    have h1 : dist (w.v040221 P y) (w.v886128.v896483 P sc.n (s P) E) ≤ f P := hfy P hP E w644620
    have h2 : dist (w.v886128.v896483 P sc.n (s P) E) (w.v886128.v896483 P sc.n a E) ≤ r₁ := by
      have hsq := w.w210545 w134757 (hst P hP) (fun α => (J α).w321324) w904687
      have hdist : dist (w.v886128.v896483 P sc.n (s P) E) (w.v886128.v896483 P sc.n a E) =
          Real.sqrt (∑ α, Cone.w521941 (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.w521941 (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.w521941 (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.w881905 _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.v886128.v896483 P sc.n a E) (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α))) ≤
        N * sc.e := by
      calc dist (w.v886128.v896483 P sc.n a E) (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.v886128.v439092 P sc.n (a α) (E α)) (w.v040221 P ((J α).Y (X α))) :=
            w121177 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            exact (dist_comm _ _).trans_le (w599502 α (Finset.mem_univ α) (E α) (hIs α))
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α))) (w.v040221 P (w.v377735 J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact w860387
    have h2' : @dist ((w.A.res P).M.F) _ (w.v886128.v896483 P sc.n (s P) E) (w.v886128.v896483 P sc.n a E) ≤ r₁ := h2
    have w977972 : @dist ((w.A.res P).M.F) _ (w.v886128.v896483 P sc.n a E)
        (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α))) ≤ N * sc.e := h3
    have w631905 := dist_triangle4 (w.v040221 P y) (w.v886128.v896483 P sc.n (s P) E) (w.v886128.v896483 P sc.n a E)
      (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α)))
    have w810073 := dist_triangle (w.v040221 P y) (w381257 Finset.univ fun α => w.v040221 P ((J α).Y (X α)))
      (w.v040221 P (w.v377735 J X))
    rw [hη]
    linarith
  have w657004 : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w117673 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have w762077 := w976314.w388244 hG he0 he1 hN1 w729139 sc.w659948 hB (by linarith) w382075 hc0 w344235 hI0 hI
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (Fintype.card w.D : ℝ) * (B + I + w.w809109 * (2 * (N * (sc.G + 2)) + 1) *
        (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [w657004]; linarith
  have hx : w.v090508 y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have w578794 : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by
    have h : sc.G + 2 ≤ N * (sc.G + 2) := le_mul_of_one_le_left (by linarith) hN1
    linarith only [hR, h, he1, he0, hG]
  have w478058 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.w761885 hx w595570 (by positivity) w578794 w478058 hK sc.ω hIn w869096 hε
  have w478989 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [w478989] at key
  have w730201 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.v377735 J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.v377735 J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have w842823 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        w865406 w730201 (min_le_left _ _) (min_le_right _ _) hN1 w922698 he0 he1 hNe he'0 w681963

end w178017

end w883580.Field.v690086
