import P.M86149
import P.M98575
import P.M79075
import P.M46515
import P.M40161
import P.M74046
import P.M72146

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w227047 (A : v746865) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ w919496.rel S T ∧ w919496.rel S T ≤ 1 :=
  ⟨sub_nonneg.2 (w919496.strict.monotone inf_le_left),
    (sub_le_self _ (w560912.w919790 _)).trans ((w560912.w021539 _).trans_eq (A.pl q).w136977)⟩

private theorem w209821 (A : v746865) (q : Nat.Primes) (T : A.M.Sub Unit) :
    w225675 (w560912.v777704 T).w219048 ≤ 1 := by
  have hm := (A.pl q).w136977
  have hsq : w225675 (w560912.v777704 T) ^ 2 ≤ 1 :=
    (w560912.w626534 T).trans_le ((w560912.w021539 T).trans_eq hm)
  exact (w560912.w257955 hm (w560912.v777704 T)).trans ((sq_le_one_iff₀ (w603083 _)).1 hsq)

namespace v235887.v295377
variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : v235887 K dep τ}
  (V : a.v295377)

private theorem w365093 (h : K.w919035) :
    4 + 2 * (K.w717789 3 * K.J) + 2 * (K.w717789 10 * K.J) + K.w717789 10 * K.J +
      K.J * (2 * K.w717789 60 + 1 + 2 * K.w717789 10) + 2 * K.w717789 4 * K.J ≤
        K.w717789 2 * K.J := by
  have w513829 := h.w388164
  have w264636 := h.w823120 (i := 60) le_rfl
  have h₁ := h.w057182 (i := 2) (j := 3) (by norm_num)
  have h₂ := h.w057182 (i := 3) (j := 4) (by norm_num)
  have h₃ := h.w057182 (i := 4) (j := 10) (by norm_num)
  have h₄ := h.w057182 (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.w717789 3 + 2 * K.w717789 4 + 5 * K.w717789 10 + 7 * K.w717789 60 ≤
      K.w717789 2 := by
    linarith [h.w978070 60]
  nlinarith [mul_le_mul_of_nonneg_right hsum (zero_le_one.trans w513829),
    mul_nonneg (sub_nonneg.2 w264636) (zero_le_one.trans w513829)]

theorem w443944 (h : K.w919035) (hs : w554842 K dep τ) (z : ι → ℤ) (ω : ι → ℝ≥0)
    (γ : ℝ) (x x' : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (w040236 : a.w655499 ω)
    (hω : ∀ l, ω l ≤ 1) (w732723 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.v783589 a.w736792)
    (hx' : x'.v783589 a.w736792) (hw : w756867 x + w756867 x' ≤ K.Q)
    (w085086 : ∀ β, x.eval V.w130487 ≤ V.w130487 ⟨0, 0, Pi.single β 1, 0⟩)
    (w562577 : (x.eval V.w130487 ⊔ x'.eval V.w130487) ⊓
      V.w130487 ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.w130487) :
    w620020.w695190 A a.q (x.eval V.w130487) (x'.eval V.w130487) ≤
      γ * K.w338779 * K.J * w919496.rel (x.eval V.w130487) (x'.eval V.w130487) -
        a.w653858 z (x.eval V.w130487) - a.w653858 0 (x'.eval V.w130487) +
        K.w717789 2 * K.J := by
  obtain ⟨p, w680294, w500177, w817501⟩ := w040236
  set S := x.eval V.w130487
  set T := x'.eval V.w130487
  set c : w036615 dep → ℝ≥0 := fun β => ω (G.w036615.v153197 β)
  have w513829 : 0 ≤ K.J := h.w705503.le
  have hc : ∀ β, c β ≤ 1 := fun β => hω _
  obtain ⟨y', hyy', hsub⟩ := V.w351147 h hs c hc
  have hrep := (V.rep_spec 0 c fun β => ⟨zero_le, hc β⟩).2.1
  set y := V.rep 0 c
  have hS : A.v968609 S := (V.w151701 h hs x hx (le_of_add_le_left hw)).1
  have hT : A.v968609 T := (V.w151701 h hs x' hx' (le_of_add_le_right hw)).1
  have w800715 : ∀ U, w620020.w653858 d a.q a.Λ U + K.J * w530770 (w560912.v777704 U).w219048 y.w219048 - K.w717789
      10 * K.J ≤
      w620020.w653858 d a.q p U := by
    intro U
    have w815496 := (w500177 _ (hrep.mono h (h.w216088 (by norm_num)) (by norm_num)
      (h.w037240 10))).2 (w560912.v777704 U)
    have hΛ := (w620020.w805959.w502595 A d a.q a.Λ a.w907786).1 U 1
    have hp := (w620020.w805959.w502595 A d a.q p w680294).1 U 1
    simp only [w620020.w680012, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hn := mul_le_mul_of_nonneg_left (w209821 A a.q U)
      (mul_nonneg (h.w978070 10).le w513829)
    linarith
  have w974735 : ∀ U, U = S ⊔ T ∨ U = S ⊓ T →
      w620020.w653858 d a.q p U ≤ K.J * w530770 (w560912.v777704 U).w219048 y.w219048 + K.w717789 3 * K.J := by
    rintro U (rfl | rfl)
    · exact V.w287563 h hs ω p (x ⊔ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
    · exact V.w287563 h hs ω p (x ⊓ x') hω w680294 w500177 ⟨hx, hx'⟩ hw
  have hgy : dist (a.move z • y) y ≤ 2 * K.w717789 60 + 1 := by
    have w621592 := (hrep.smul h (a.move z) a.w024166.1).w606910 h (a.w299417 z hz)
    have hframe : K.w876224 a.frame (G.wt dep 0 c) (a.move z • y) (K.w717789 60) 99 1 := by
      have := (w444176.w067947 (K := K) a.frame z 0 c 1 (a.move z • y)
        (K.w717789 60) 99 1 fun β => Or.inl zero_le).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have w887369 := (w444176.w977628 h (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
      (w525460 h hs).2.2).2.1
    have hQ : 1 + 1 ≤ K.Q ^ 59 := by
      have := h.w811410 (i := 0) (j := 59) (by norm_num)
      rw [pow_zero] at this
      omega
    have hd := hframe.w890664 h w887369 hrep (by norm_num) (by norm_num) hQ
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have w754708 : (S ⊔ T) ⊓ y.step (V.level 0 c γ) ≤ T := by
    have e : V.w130487 ⟨0, 0, c, γ⟩ = y.step (V.level 0 c γ) := by
      simp only [w130487, a.w903153]
      exact A.act.one Unit _
    rw [← e]
    exact w562577
  have hIB := w403962.w816080.w443944 d hS hT w680294 w513829 w754708 (hsub _ w085086) w974735 w800715
    (w817501 z hz w732723)
  obtain ⟨hr0, hr1⟩ := w227047 A a.q S T
  have w358223 : a.w653858 0 T = w620020.w653858 d a.q a.Λ T :=
      by simp [w653858, a.w903153]
  have w658518 : a.w653858 z S = w620020.w653858 d a.q (a.move z • a.Λ) S := rfl
  have w378092 := (V.w281947 0 c γ).2
  have hA : K.J * (V.level 0 c γ : ℝ) * w919496.rel S T ≤
      γ * K.w338779 * K.J * w919496.rel S T + 2 * K.w717789 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w378092 w513829) hr0
    have h₂ := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg zero_le_two (h.w978070 4).le) w513829) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgy (mul_le_mul_of_nonneg_left hyy' zero_le_two)) w513829
  rw [w358223, w658518]
  linarith [w365093 h, hIB]

private theorem w253472 (S : w361980 d n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.w992336 (sz x * c) (r x)) →
      S.w992336 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, -, w264725, -⟩ := w464206
  intro l
  induction l with
  | nil =>
    intro _
    refine hmono S 0 _ _ _ (w264725 S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine hmono S _ _ _ _ (hand S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

theorem w756131 (h : K.w919035) (hs : w554842 K dep τ)
    (𝒲 : List (w689164 (G.v995607 dep (ι → ℤ)))) (M : ℤ) (w264725 : ∀ x ∈ 𝒲, x.v783589 a.w736792)
    (hw : (𝒲.map w756867).sum ≤ K.Q) (hM : M ≠ 0) (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ P ∈ K.level.w473136, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
      ∃ E : w536022 dep → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲,
        |w919496.val (x.eval V.w130487) -
          w919496.val (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E)| ≤
            w756867 x * (6 / (K.Q : ℝ) ^ 4) := by
  obtain ⟨-, -, -, -, -, -, -, hmono, hand, -, hex, -, -, hdvd, -⟩ := w464206
  have hμ : 0 ≤ K.μ := h.w837146
  have w601594 : ∀ x ∈ 𝒲, K.level.w992336 (w756867 x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, w239044 ((P : ℕ) ^ n) a.frame E (90 * K.π) →
        w919496.v560712 (A.red P (x.eval V.w130487))
          (x.eval fun i => a.w696550 i.y i.s i.t (i.β * K.w338779) P E) ≤
            w756867 x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : w756867 x ≤ K.Q :=
      (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hw
    have w004267 := h.w811410 (i := 1) (j := 9) (by norm_num)
    have w240261 : w756867 x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at w004267; omega
    have w592256 := v235887.w122264.eval h hs V.w130487
      (fun i => a.w696550 i.y i.s i.t (i.β * K.w338779)) (5 / (K.Q : ℝ) ^ 4) 3 x
      ((w264725 x hx).mono fun i hi => (V.w379186 h hs i hi).2) w240261
    exact hmono K.level _ _ _ _ w592256.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have w887369 := (w444176.w977628 h (Z' := a.frame) 1 a.w024166 (fun α => (a.size α).2)
    (w525460 h hs).2.2).1
  have w713276 : K.level.w992336 1
      fun P => P ≠ a.q := ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hcard : ((𝒲.map w756867).sum : ℝ) * (4 * K.μ) + 2 * (K.Q * K.J) + 1 + 0 <
      K.level.w473136.card := by
    refine h.w580372 ?_
    have h₁ : ((𝒲.map w756867).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (by linarith)
    have h₂ : (K.Q : ℝ) * K.J ≤ K.μ := by
      have := mul_le_mul_of_nonneg_right (h.w360916 (i := 1) (j := 20) (by norm_num))
        h.w705503.le
      rw [pow_one] at this
      exact this.trans h.w259884
    have h₃ := h.w473987 (i := 1) (j := 60) (by norm_num)
    rw [pow_one] at h₃
    have h₄ : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
      mul_le_mul_of_nonneg_right (by linarith [h.w768790]) hμ
    linarith [h.w284973]
  obtain ⟨P, w755951, ⟨⟨w310906, w551916⟩, w158248⟩, E, hE⟩ := hex K.level _ _
    (hand K.level _ _ _ _ (hand K.level _ _ _ _
      (hand K.level _ _ _ _ (w253472 K.level w756867 (4 * K.μ) _ 𝒲 w601594)
        (hdvd K.level M (K.Q * K.J) hM w625586)) w713276) w887369) hcard
  refine ⟨P, w755951, w158248, w551916.1, E, hE.1, fun x hx => ?_⟩
  have hd := (w310906 x hx).2 E ⟨hE.1, hE.2.trans (by linarith [h.w987722.1])⟩
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (h.w108856 4) (h.w360916 (by norm_num))
  have w107972 : w919496.val (A.red P (x.eval V.w130487)) = w919496.val (x.eval V.w130487) :=
    A.w884336 P _
  rw [← w107972]
  refine (w919496.w318761 _ _).trans (hd.trans ?_)
  have w911673 : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end v235887.v295377

end w403962.w816080
