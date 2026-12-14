module
public import P.M92117
public import P.M65100
public import P.M37043
public import P.M73529
public import P.M25350
public import P.M63088
public import P.M45132
public import P.M13199
public import P.M24599
public import P.M29030
public import P.M88280
public import P.M16580

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w376523
open w357961 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w437676 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (w663863 p j α : w820567 κ Ps n) := by
  intro a b h
  simp only [w663863] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem w446371 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (w663863 p n a : w820567 κ Ps n) ≠ w663863 p (2 * n + 1) b := by
  simp only [w663863, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem w388241 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) (a : κ) :
    (w663863 p (2 * n + 1) a : w820567 κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [w663863, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem w286024 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (w663863 p n a : w820567 κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [w663863, if_neg (show n ≠ 0 by omega)]

end w883580.Field.v690086.w993584.w376523

namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w270111 (hH : w416668 L) : ∃ w168776 : ℕ, 10 ≤ w168776 ∧ ∀ c₂ : ℕ, w168776 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
      σ ≠ 1 →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ p (hp : p ∈ Ps),
      (w.v485645 p).b (U.lv.Λ.v749107 U.lv.w117843)
          ((w.v485645 p).v885041 (w464398 w p (fun α => U.lv.w117843 (w663863 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (w147085 p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := w328359 hH
  obtain ⟨a₂, ha₂, h₂⟩ := w077875 hH
  obtain ⟨a₃, ha₃, h₃⟩ := v569708 hH
  obtain ⟨a₄, h₄⟩ := w987035 hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have w754179 : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := w888503 (L := L) c₂ cF
  obtain ⟨b₃, w877967⟩ := w825940 (L := L) c₂ cF w754179
  obtain ⟨b₄, w207071⟩ := w576887 (L := L) c₂ cF w754179
  obtain ⟨w758661, w728371⟩ := w016114 (L := L) c₂ cF w754179
  obtain ⟨b₆, w788767⟩ := w658316 (L := L) c₂ cF
  obtain ⟨w993495, w490603⟩ := w397117.w595755 (L := L) c₂ cF w754179
  obtain ⟨b₈, w960011⟩ := w685347.w814699 (L := L) c₂ cF w754179
  refine ⟨b₁ + b₂ + b₃ + b₄ + w758661 + b₆ + w993495 + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.w536504
  have hn : 1 ≤ sc.n := sc.w098468
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → w820567 κ Ps sc.n := fun α => w663863 P sc.n α with hpos
  set w785716 : κ → w820567 κ Ps sc.n := fun α => w663863 P (2 * sc.n + 1) α with hft
  have w686347 : Function.Injective pos := w376523.w437676 P sc.n
  have w269483 : Function.Injective w785716 := w376523.w437676 P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ w785716 b := fun a b => w376523.w446371 hn P a b
  have w998640 : ∀ a, U.lv.Λ.part (w785716 a) = 0 := fun a => by
    rw [show w785716 a = _ from w376523.w388241 P a]
    exact U.lv.w077875 P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have w879478 : (100 : ℝ) ≤ sc.T := K.w509209
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w874779 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.w654594.1.2.2.2.1
  have w814361 : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < w685664 g sc.T := by
    unfold w685664
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ w147085 p := (p.1.P).2.two_le
  have w934925 := w933451 hP2 hx
  have w782111 : 0 < w263051 (w147085 p) (w685664 g sc.T) := by
    have : (0 : ℝ) < w263051 (w147085 p) (w685664 g sc.T) := by linarith [w934925.1]
    exact_mod_cast this
  set s₀ := w202426 (w147085 p) (w685664 g sc.T) sc.n with hs₀
  set ω := w697616 (w147085 p) (w685664 g sc.T) sc.n with hω
  have hPs : w147085 p ∣ s₀ := by
    simp only [hs₀, w202426]
    exact dvd_pow w934925.2.2 (by omega)
  have w827117 : s₀ ∣ ω := by
    simp only [hs₀, hω, w697616]
    exact dvd_mul_right _ _
  have w038838 : ω ≠ 0 := by
    simp only [hω, w697616, w202426]
    positivity
  haveI : NeZero ω := ⟨w038838⟩
  obtain ⟨W, hW⟩ := w495985.w945056 U ω
  have w651203 : w369767 (fun o γ => U.lv.w117843 γ o) := w495985.w602893 U
  have w621878 := w207071 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  have hnr := w728371 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
  have w752127 : ∀ α, K.w677233 (w115894 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have w504615 : ∀ α, K.w677233 (w115894 (Ps := Ps) g sc.T sc.n q (w785716 α)) := fun α => (hF α).2.2.2.2.2.1
  have w930558 : ∀ α, K.v886155 (w115894 (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      w376523.w286024 hn P α
    rw [e]
    exact w788767 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (w877967 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ K (w820567 κ Ps sc.n)
    (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.w033691 p hp)
    w621878 U.lv.w117843 w651203 hnr pos w785716 w686347 w269483 hdisj w998640 s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    w752127 w504615 (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW w827117 hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set w282358 : ℝ≥0 := Finset.univ.sup s' with w193930
  set t : κ → ℝ≥0 := fun α => s' α / w282358 with ht'
  have hle : ∀ α, s' α ≤ w282358 := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = w282358 • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : w282358 = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have w445201 : (w282358 : ℝ) ≤ g.β * sc.T := by
    have h : w282358 ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.w420401 p (K.U.w978769 (fun α => w115894 (Ps := Ps) g sc.T sc.n q (pos α)) (K.w858108 w752127)
    fun α => U.lv.w117843 (pos α)) with hu
  set w737203 : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * w225675 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) with w868186
  have w869885 : 0 ≤ w737203 := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have w004267 : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ w225675 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) := dist_nonneg
    positivity
  have hchain : w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) u ≤
      w530770 u (w.w420401 p (U.lv.Λ.v749107 (w367733 w U.lv.w117843 pos W))) + w737203 := by
    have := e1; have := e2; simp only [w868186]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (w604244 1 (w564402 (w477810 g sc.T) (K.iA α) (w998438 p)) -
    U.sc₂.T ^ (-4 : ℤ)) with w202142
  have w012778 : w369767 (fun o α => U.lv.w117843 (pos α) o) := w495985.w031342 U w686347
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (w477810 g sc.T) sc.T σ p κ K
    (fun α => w115894 (Ps := Ps) g sc.T sc.n q (pos α)) (K.w858108 w752127) w930558
    (fun α => U.lv.w117843 (pos α)) w012778 t ht
  have w694113 := h₃ c₂ (by omega) cF hcF w U.sc₂ (w477810 g sc.T) sc.T σ p κ K (w820567 κ Ps sc.n)
    (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.w033691 p hp)
    w621878 U.lv.w117843 w651203 hnr pos w686347 (K.w858108 w752127) ω W hW (hPs.trans w827117) hom u (Or.inr rfl) t ht w737203 υ
    w869885 hchain hM
  have hR := w093324.w573806 p
  have w032394 := w490603 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U p hp
  rw [← w868186] at w032394
  have w721173 := w960011 c (by omega) w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U (w282358 : ℝ) (NNReal.coe_nonneg w282358) w445201
  have w749115 : ∀ α, Real.log (w998438 p) - 3 * g.η ≤
      w604244 1 (w564402 (w477810 g sc.T) (K.iA α) (w998438 p)) := fun α =>
    (w962778 (w477810 g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) (w233149 w p U.lv.w117843 pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (w147085 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (w147085 p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [w202142, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (w147085 p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (w749115 α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := w524491.w503013 w p (fun α => U.lv.w117843 (pos α)) w012778 (U.lv.Λ.v749107 U.lv.w117843) s' t w282358 hst
  have w182475 : (w282358 : ℝ) * ∑ α, (t α : ℝ) * (Real.log (w147085 p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (w147085 p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ w282358 := NNReal.coe_nonneg w282358
  calc _ ≤ (w282358 : ℝ) * w530770 (w.w420401 p (U.lv.Λ.v749107 U.lv.w117843)) (w233149 w p U.lv.w117843 pos t) +
          2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 := hB
    _ ≤ (w282358 : ℝ) * (∑ α, (t α : ℝ) * (Real.log (w147085 p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 := by gcongr
    _ = ∑ α, s α p * (Real.log (w147085 p : ℝ) + 3 * g.η) +
          ((w282358 : ℝ) * sc.T ^ (-10 : ℤ) + 2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048) := by
      rw [mul_add, w182475]; ring
    _ ≤ _ := by linarith

end w883580.Field.v690086.w993584
