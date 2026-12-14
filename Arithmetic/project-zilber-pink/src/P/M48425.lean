module
public import P.M65123
import P.M74352
import P.M03597
import P.M95206
import P.M70818
import P.M42796
import P.M90663
import P.M30674
import P.M84161
import P.M11481
import P.M67268
import P.M17797
import P.M36267
import P.M68071

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field



open w991146

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

theorem w543569 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    w369767 (T.w365126 β N') := by
  have hM := w543922 w hY hN
  haveI : NeZero (w.w116540 Y N') := ⟨by omega⟩
  have h : w369767 (v908891 (v724479 Y 0) (v724479 (w.w116540 Y N') 1)) :=
    w250976.2 ⟨v724198.w333730 hY 0, v724198.w333730 hM 1, v724198.w545128 (w076045 (by norm_num))⟩
  exact w523873 h (T.v034202 β N')

theorem w968874 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    w369767 (T.w246095 β N') := by
  have hM := w543922 w hY hN
  haveI : NeZero (w.w116540 Y N') := ⟨by omega⟩
  have h : w369767 (v908891 (v724479 Y 0) (v724479 (w.w116540 Y N') 2)) :=
    w250976.2 ⟨v724198.w333730 hY 0, v724198.w333730 hM 2, v724198.w545128 (w076045 (by norm_num))⟩
  exact w523873 h (T.v034202 β N')

theorem w945478 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    w704569 (w886509 (w.w451229 Y N')) (v908891 (T.w365126 β N') (T.w246095 β N')) := by
  have hM := w543922 w hY hN
  haveI : NeZero (w.w116540 Y N') := ⟨by omega⟩
  intro o o' h
  have h1 : T.w365126 β N' o = T.w365126 β N' o' := congrArg Prod.fst h
  have h2 : T.w246095 β N' o = T.w246095 β N' o' := congrArg Prod.snd h
  have e1 : (v724479 Y 0 o, v724479 (w.w116540 Y N') 1 o) = (v724479 Y 0 o', v724479 (w.w116540 Y N') 1 o') :=
    (T.v034202 β N').injective h1
  have e2 : (v724479 Y 0 o, v724479 (w.w116540 Y N') 2 o) = (v724479 Y 0 o', v724479 (w.w116540 Y N') 2 o') :=
    (T.v034202 β N').injective h2
  simp only [Prod.mk.injEq] at e1 e2
  funext ⟨m, hm⟩
  simp only [w178017.w451229, w883580.w000129, Finset.mem_insert, Finset.mem_singleton] at hm
  show o m = o' m
  rcases hm with rfl | rfl | rfl
  · have e := e1.1
    rw [v724198.w201723 hY, v724198.w201723 hY] at e
    exact (v724198.w185648 _ _).injective e
  · have e := e1.2
    rw [v724198.w201723 hM, v724198.w201723 hM] at e
    exact (v724198.w185648 _ _).injective e
  · have e := e2.2
    rw [v724198.w201723 hM, v724198.w201723 hM] at e
    exact (v724198.w185648 _ _).injective e

theorem w477884 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (i : Fin 2) : Loc (T.V β N' i) := by
  have hU := w370985 T β N'
  have hU' := w633496 T β N'
  fin_cases i
  · exact (w599473 Y (w.w116540 Y N')).w966344 hU
  · refine (w599473 Y (w.w116540 Y N')).w966344 fun o o' h => ?_
    simp only [w178017.w874671.V, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hU o o' h, hU' o o' h]

theorem w975264 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) : w704569 (T.v080436 β N' l) (w886509 (w.w451229 Y N')) := by
  have hf := w384872 T β N' l
  intro o o' h
  refine hf o o' ?_
  have g : ∀ (q k : ℕ), v558972 q k ∈ w.w451229 Y N' → v724479 q k o = v724479 q k o' := by
    intro q k hk
    have := congrFun h ⟨v558972 q k, hk⟩
    simp only [v724479]
    exact congrArg (fun x : Fin _ => ((x : ℕ) : ZMod q)) this
  have m0 : v558972 Y 0 ∈ w.w451229 Y N' := by simp [w178017.w451229, w883580.w000129]
  have m1 : v558972 (w.w116540 Y N') 1 ∈ w.w451229 Y N' := by simp [w178017.w451229, w883580.w000129]
  have w066881 : v558972 (w.w116540 Y N') 2 ∈ w.w451229 Y N' := by simp [w178017.w451229, w883580.w000129]
  simp only [w881442, v908891, g _ _ m0, g _ _ m1, g _ _ w066881]

open w075803.w110713 in
theorem w682595 {K : Type} [Field K] (W : w058570 K) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N']
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (l : Bool × 𝓞 L) :
    w225675 (w851296 W (T.v080436 β N' l)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.w116540 Y N')) := by
  have hM := w543922 w hY hN
  haveI : NeZero (w.w116540 Y N') := ⟨by omega⟩
  set M := w.w116540 Y N' with w357003
  have hloc := w599473 Y M
  have hf := w384872 T β N' l
  have w722820 : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hH : w357961.w080701.H (w881442 Y M) ≤ 2 * Real.log ((Y : ℝ) * M) := by
    have h := w093035 hloc
    have hc : (Fintype.card (ZMod Y × ZMod M × ZMod M) : ℝ) = (Y : ℝ) * M * M := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * M * M) = Real.log Y + Real.log M + Real.log M := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * M) = Real.log Y + Real.log M :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg w722820, Real.log_nonneg hM1]
  have e := w761826 (W := W) (hloc.w966344 hf)
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (w899499 hloc hf).trans hH))

theorem v970255 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    ∃ g : w328301, w205776 g (T.V β N' 0) = (fun o => T.V β N' 0 o + T.V β N' 1 o) ∧
      w205776 g (T.V β N' 1) = fun o => -T.V β N' 1 o := by
  classical
  set M := w.w116540 Y N' with w357003
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = M - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, w066047 τ (w066047 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = M - 2
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({v558972 M 1, v558972 M 2} : Finset v642603), w066047 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = M - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [w066047, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [w066047, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : w328301 := ⟨w266480 τ, ⟨_, w063112.w192030 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : w131897), w205776 g (v724479 q l) o = ((o (w066047 τ (v558972 q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [w205776, Function.comp, v724479, g]
    rw [w063112.w807743]
  have e1 : w066047 τ (v558972 M 1) = v558972 M 2 := by
    (simp only [w066047, v558972, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : w066047 τ (v558972 M 2) = v558972 M 1 := by
    (simp only [w066047, v558972, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : w066047 τ (v558972 Y 0) = v558972 Y 0 := by
    by_cases h : Y - 2 = M - 2
    · (simp only [w066047, v558972, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [w066047, v558972, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, v724479 M 1 (g.1.symm o) = v724479 M 2 o := by
    intro o
    have := hc M 1 o
    rw [e1] at this
    rw [show v724479 M 1 (g.1.symm o) = w205776 g (v724479 M 1) o from rfl, this]
    rfl
  have h2 : ∀ o, v724479 M 2 (g.1.symm o) = v724479 M 1 o := by
    intro o
    have := hc M 2 o
    rw [e2] at this
    rw [show v724479 M 2 (g.1.symm o) = w205776 g (v724479 M 2) o from rfl, this]
    rfl
  have h0 : ∀ o, v724479 Y 0 (g.1.symm o) = v724479 Y 0 o := by
    intro o
    have := hc Y 0 o
    rw [e0] at this
    rw [show v724479 Y 0 (g.1.symm o) = w205776 g (v724479 Y 0) o from rfl, this]
    rfl
  have hU : ∀ o, T.U β N' (g.1.symm o) = T.U' β N' o := by
    intro o
    show w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 (g.1.symm o), v724479 M 1 (g.1.symm o))) =
      w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 2 o))
    rw [h0 o, h1 o]
  have hU' : ∀ o, T.U' β N' (g.1.symm o) = T.U β N' o := by
    intro o
    show w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 (g.1.symm o), v724479 M 2 (g.1.symm o))) =
      w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 1 o))
    rw [h0 o, h2 o]
  refine ⟨g, ?_, ?_⟩
  · funext o
    show T.V β N' 0 (g.1.symm o) = T.V β N' 0 o + T.V β N' 1 o
    simp only [w178017.w874671.V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU]
    ring
  · funext o
    show T.V β N' 1 (g.1.symm o) = -T.V β N' 1 o
    simp only [w178017.w874671.V, Matrix.cons_val_one, Matrix.cons_val_fin_one, hU, hU']
    ring

theorem w104564 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') {P : Nat.Primes}
    (hP : P ∈ w.w467740) (w498202 : Y < (P : ℕ)) {n : ℕ} (hmN : (P : ℕ) ^ n ≤ N') :
    ∃ E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n), w369767 (v908891 (E 0) (E 1)) ∧
      Indep (E 1) (v908891 (T.V β N' 0) (E 0)) ∧
      ∀ i, v780494 (fun o => E i o ≠ w.w293067 P n (T.V β N' i o)) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
  classical
  have hM := w543922 w hY hN
  haveI : NeZero (w.w116540 Y N') := ⟨by omega⟩
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  haveI : NeZero (Y * N') := ⟨Nat.mul_ne_zero (NeZero.ne Y) (NeZero.ne N')⟩
  set M := w.w116540 Y N' with w357003
  obtain ⟨w102753, w436371⟩ := (w178017.w104564 w hP (n := n) (β := β) (T.w543569 β hY hN)).choose_spec
  set E₀ := (w178017.w104564 w hP (n := n) (β := β) (T.w543569 β hY hN)).choose
  set R₀ : w131897 → ZMod ((P : ℕ) ^ n) := fun o => w.w293067 P n (T.U β N' o) with hR₀
  have w741944 : w704569 R₀ (w881442 Y M) := fun o o' h => by
    simp only [hR₀]
    rw [w370985 T β N' o o' h]
  have w106480 : Loc R₀ := (w599473 Y M).w966344 w741944
  obtain ⟨w465394, U₁, hdis, w001533, -, w247003, w291443⟩ :=
    v724198.w445814 (Z := fun _ : w131897 => ()) w106480 w102753 (v724198.w873154 w102753.1) (w.w451229 Y N')
  set W := v908891 (v908891 (v724479 Y 0) (v724479 M 1)) (w886509 U₁) with w591657
  have w425218 : DependsOn W ((({v558972 Y 0} ∪ {v558972 M 1}) ∪ U₁ : Finset v642603) : Set v642603) :=
    w063112.w020749
      (w063112.w020749 (v724198.w542097 Y 0) (v724198.w542097 M 1))
      (w063112.w866709 U₁)
  have w791558 : Loc W := ⟨_, w425218⟩
  have w310647 : v558972 M 2 ∈ w.w451229 Y N' := by simp [w178017.w451229, w883580.w000129, w357003]
  have h2U : v558972 M 2 ∉ U₁ := Finset.disjoint_left.1 hdis w310647
  have w300802 : Indep (v724479 M 2) W := by
    refine w188743 (v724198.w542097 M 2) w425218 ?_
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨⟨w076045 (by norm_num), w076045 (by norm_num)⟩, h2U⟩
  have w501159 : w704569 R₀ W := fun o o' h => by
    have h0 : v724479 Y 0 o = v724479 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : v724479 M 1 o = v724479 M 1 o' := congrArg (fun x => x.1.2) h
    show w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 1 o))) =
      w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o', v724479 M 1 o')))
    rw [h0, h1]
  have hZW : w704569 (v908891 (T.V β N' 0) w465394) W := fun o o' h => by
    have h0 : v724479 Y 0 o = v724479 Y 0 o' := congrArg (fun x => x.1.1) h
    have h1 : v724479 M 1 o = v724479 M 1 o' := congrArg (fun x => x.1.2) h
    have ht : w886509 U₁ o = w886509 U₁ o' := congrArg Prod.snd h
    have hV : T.V β N' 0 o = T.V β N' 0 o' := by
      show w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 1 o)) =
        w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o', v724479 M 1 o'))
      rw [h0, h1]
    have hE : w465394 o = w465394 o' := w291443 o o' (by
      show (((), R₀ o), w886509 U₁ o) = (((), R₀ o'), w886509 U₁ o')
      rw [w501159 o o' h, ht])
    show (T.V β N' 0 o, w465394 o) = (T.V β N' 0 o', w465394 o')
    rw [hV, hE]
  let G : (ZMod Y × ZMod M) × ((m : U₁) → Fin (w855532.size (m : v642603))) → ZMod M → ZMod ((P : ℕ) ^ n) :=
    fun v t => w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v.1.1, t))) - w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v.1.1, v.1.2)))
  have hG : ∀ (v : (ZMod Y × ZMod M) × ((m : U₁) → Fin (w855532.size (m : v642603)))) (S : Finset (ZMod ((P : ℕ) ^ n))),
      ((Finset.univ.filter fun x => G v x ∈ S).card : ℝ) / Fintype.card (ZMod M) ≤
        (S.card : ℝ) / Fintype.card (ZMod ((P : ℕ) ^ n)) + ((P : ℕ) ^ n : ℝ) / N' := by
    intro v S
    have := w932345.w831197 T β hY hN hP w498202 v.1.1 (w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v.1.1, v.1.2)))) S
    convert this using 4
  obtain ⟨w926895, w370286, w644765, w300497⟩ :=
    w932345.w251780 w791558 (v724198.w333730 hM 2) w300802 hZW G hG
  have w148780 : ∀ o, G (W o) (v724479 M 2 o) = w.w293067 P n (T.V β N' 1 o) := by
    intro o
    show w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 2 o))) -
        w.w293067 P n (w136914 (w.v072991 β) (T.v034202 β N' (v724479 Y 0 o, v724479 M 1 o))) = w.w293067 P n (T.U' β N' o - T.U β N' o)
    rw [map_sub]
    rfl
  have w595136 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have w722820 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hm0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
  have w055743 : (((P : ℕ) ^ n : ℕ) : ℝ) / ((Y * N' : ℕ) : ℝ) ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) w595136]
    nlinarith [mul_nonneg hm0 w595136.le]
  have hb1 : ((P : ℕ) ^ n : ℝ) / N' ≤ 2 * ((P : ℕ) ^ n : ℝ) / N' := by
    rw [div_le_div_iff_of_pos_right w595136]
    linarith
  refine ⟨![w465394, w926895], ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact w250976.2 ⟨w001533, w370286, (v724198.w667195 w644765 (w240671 _ _)).symm⟩
  · simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using w644765
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      exact (w247003.trans w436371).trans w055743
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine le_trans (le_of_eq ?_) (w300497.trans hb1)
      refine w063112.w262259 fun o => ?_
      rw [w148780 o]

theorem w271250 (β : L ≃ₐ[ℚ] L) {S ζ' : ℝ} {n N' : ℕ} [NeZero Y] [NeZero N'] [NeZero (Y * N')] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hS : 1 ≤ S) (w246507 : S ^ 5 ≤ (Y : ℝ)) (hIn : w.w231743 ω) (w223238 : ω.v820467 Y ζ') (hζ : ζ' ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w.w428852 ω S n (T.V β N') β (Y * N') := by
  have w597482 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have w594193 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨T.w477884 β, ⟨T.w365126 β N', T.w543569 β hY hN, rfl⟩, T.v970255 β hY hN, ?_⟩
  intro P hP
  obtain ⟨w498202, w768970⟩ := w223238 P hP
  have w572634 : P ∈ w.w467740 := hIn hP
  have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
  have w094430 : 0 < (P : ℕ) := P.2.pos
  have w773064 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ (by positivity) hP2 n
  have w194575 : (1 : ℝ) ≤ 2 * Y := by linarith
  have w419551 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
  have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := w419551 ▸ hq
  have w128625 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have w036682 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
  have hmN : (P : ℕ) ^ n ≤ N' := by
    have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc (Y : ℝ) ≤ 2 * Y := by linarith
        _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ w194575 (by norm_num)
    have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
      have := h1.trans w036682
      nlinarith
    exact_mod_cast w773064.trans h2
  have w032394 : 2 * ((P : ℕ) ^ n : ℝ) / N' ≤ v918804 S := by
    have w384043 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
      calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
        _ = (S ^ 5) ^ 5 := by ring
        _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) w246507 5
    have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
      have w008945 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
      rw [w008945] at w036682
      nlinarith [pow_pos w597482 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
    rw [v918804, div_le_iff₀ w128625]
    rw [inv_pow]
    calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
      _ ≤ (S ^ 20)⁻¹ * N' := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
              mul_le_mul_of_nonneg_left w384043 (by positivity)
          _ ≤ N' := hA
  obtain ⟨E, hU, hI, he⟩ := T.w104564 β hY hN w572634 w498202 hmN
  have hE : E = ![E 0, E 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨E, ⟨?_, fun α => (he α).trans w032394⟩, hI⟩
  rw [hE]
  exact w120375.2 hU

end w178017.w874671

end w883580.Field.v690086
