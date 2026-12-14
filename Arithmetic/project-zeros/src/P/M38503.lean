module
public import P.M16543
public import P.M04907
public import P.M97120
import P.M51352
import P.M93406
import P.M60539

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w230885 {T : v556251} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).v663963 (w962849 v P J N) ≤ U.v663963 (w781849 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, v747052.Sub.v998217] at hx
  rw [v747052.Sub.v205885]
  convert hx j using 1
  funext _
  simp [w830422, w781849, w962849]

theorem w736501 {T : v556251} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.v663963 (w781849 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).v663963 (w962849 v P J N) := by
  rw [v747052.Sub.v186788]
  intro x hx
  rw [v747052.Sub.v205885, v747052.Sub.v998217]
  intro j
  have hj := (v747052.Sub.v186788.mp (h j)) hx
  rw [v747052.Sub.v205885] at hj
  convert hj using 1
  funext _
  simp [w830422, w781849, w962849]

theorem w808945 {T : v556251} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.w961613 A ⊤, inf_top_eq, w357961.w289466.w616425]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          w357961.w289466.w668624 _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.w961613]
          · have h := w357961.w289466.w800780 _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem w178012 {T : v556251} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (w994983 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.w857491 s n).v663963 e) :
    T.rel (Γ.map e) (T.w857491 s n) + T.rel Γ' ((T.w857491 (2 * s) n).v663963 e) ≤ T.rel (Γ.map e) (T.w857491 (2 * s) n) := by
  have w929843 : n ∈ T.C Unit := T.w455080 Unit hn
  have hle : T.w857491 (2 * s) n ≤ T.w857491 s n := v556251.w884251 (by linarith) w929843
  have w081924 := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.w857491 s n) (C := Γ.map e ⊓ T.w857491 (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have w456038 : T.rel (Γ.map e ⊓ T.w857491 s n) (Γ.map e ⊓ T.w857491 (2 * s) n) =
      T.rel (Γ.map e ⊓ T.w857491 s n) (T.w857491 (2 * s) n) := by
    rw [← T.w961613 (Γ.map e ⊓ T.w857491 s n) (T.w857491 (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.w961613, T.w961613, w456038] at w081924
  rw [w081924, ← w357961.w289466.v817723]
  gcongr
  exact w357961.w289466.w473026 _ (le_inf (v747052.Sub.v146988 e w994983) (v747052.Sub.w122697.2 he)) _

theorem w189976 {P : ℕ} (hP : P.Prime) (w552858 : T.v001542 P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (w120804 P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (v918804 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - v918804 b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (w120804 P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have w929843 : n ∈ T.C Unit := T.w455080 Unit hn
  have w543555 : n.pow (Fin J) ∈ T.C (Fin J) := v556251.v027533 w929843
  have w403284 : n.pow (Fin J) ∈ T.L (Fin J) := v556251.w112326 hn
  set Γ := v036057 b n E (G.S (k + J)) with w233997
  have hΓ : Γ ∈ T.C (Fin (k + J)) := w800428 b hn _
  have w310374 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := w962849 v P J J with w885043
  set w167535 := w499676 (w630136 v P J) J (k + J) with w509690
  have w960514 : w962849 v P J (k + J) = V * w167535 := w840342 v P J k
  set Ps := T.w857491 s (n.pow (Fin J)) with w000707
  set w260135 := T.w857491 (2 * s) (n.pow (Fin J)) with w502448
  have w577823 : Ps ∈ T.C (Fin J) := T.w647272 _ _ w543555
  have w544537 : w260135 ∈ T.C (Fin J) := T.w647272 _ _ w543555
  have w570596 : Ps = (T.w857491 s n).pow (Fin J) := v556251.w943659 s w929843
  have w298825 : w260135 = (T.w857491 (2 * s) n).pow (Fin J) := v556251.w943659 (2 * s) w929843
  set Γ' := Γ ⊓ Ps.v663963 (w962849 v P J (k + J)) with w463992
  set R := Γ.map w167535 with w726349
  have hR : R ∈ T.C (Fin J) := T.w944867 w167535 Γ hΓ
  have w201026 : R ≤ n.pow (Fin J) := (v747052.Sub.v146988 w167535 w310374).trans (v747052.Sub.w458927 w167535 n)
  set B := n.pow (Fin J) ⊓ Ps.v663963 V with w332491
  have hB : B ∈ T.C (Fin J) := T.w088030 V _ w543555 Ps w577823
  have w544230 : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have w476133 : Ps ≤ B := le_inf (T.w181628 s hs _ w543555)
    (v747052.Sub.w122697.1 (by rw [w570596]; exact v747052.Sub.w458927 V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (w357961.w421636.w306537 w543555 (v556251.w366062 s w403284)) ?_
    exact w357961.w289466.v287395 _ inf_le_right w476133
  set X := (R ⊓ B) ⊓ w260135.v663963 V with w836095
  have hXC : X ∈ T.C (Fin J) := T.w088030 V _ w544230 w260135 w544537
  have w887988 : X ≤ Ps := by
    obtain ⟨L, hL⟩ := w282476 v hP.pos J
    have hc : ((w120804 P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((w120804 P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ w260135 := by
      rw [← hL, ← v747052.Sub.v708928]
      refine (v747052.Sub.v146988 L (v747052.Sub.w122697.2 inf_le_right)).trans ?_
      rw [w298825]
      exact v747052.Sub.w458927 L _
    rw [w552858 X hXC _ hc] at h1
    have w573381 : padicValInt P ((w120804 P J : ℕ) : ℤ) = padicValNat P (w120804 P J) :=
      padicValInt.of_nat
    rw [w573381] at h1
    have e2 : w260135 = T.w857491 (padicValNat P (w120804 P J) : ℝ)
        (T.w857491 (2 * s - padicValNat P (w120804 P J)) (n.pow (Fin J))) := by
      rw [w502448, ← v556251.w571527 _ _ w543555]
      congr 1
      ring
    rw [e2, v556251.w369498 _ hXC (T.w647272 _ _ w543555)] at h1
    exact h1.trans (v556251.w884251 (by linarith) w543555)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => w781849 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with w293715
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j)) := by
    have w428092 : Γ'.map w167535 = R ⊓ B := by
      rw [w463992, w960514, ← v747052.Sub.v915491, v747052.Sub.w394889, w332491, ← inf_assoc, inf_eq_left.2 w201026]
    have w981684 : T.w857491 s B = Ps ⊓ w260135.v663963 V := by
      rw [w332491, v556251.w333525 s V w543555 w577823, w000707, w502448, ← v556251.w571527 _ _ w543555, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.w857491 s (n.pow (Fin J))) := by rw [inf_eq_left.2 w201026]
      _ ≤ T.rel (R ⊓ B) (T.w857491 s B) := w697578 hR hB w543555 inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (w260135.v663963 V) := by
          refine w357961.w289466.v518576 _ ?_
          rw [w981684]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf w887988 inf_le_right))
      _ = T.rel Γ' ((w260135.v663963 V).v663963 w167535) := by rw [← w428092, w357961.w289466.v817723]
      _ = T.rel Γ' (w260135.v663963 (w962849 v P J (k + J))) := by rw [v747052.Sub.v915491, w960514]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.w857491 (2 * s) n).v663963 (ev j)) := by
          refine w357961.w289466.w895721 _ _ ?_
          rw [w298825]
          exact w736501 _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j)) := w808945 _ _ _
  have w424931 : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.w857491 s n) + T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.w857491 (2 * s) n) := fun j =>
    w178012 hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [w570596]; exact w230885 _ v P J (k + J) j))
  have w781243 : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.w857491 t n) ≠ ⊤ := fun j t =>
    w357961.w421636.w306537 (T.w944867 _ _ hΓ) (v556251.w366062 t hn)
  have w896599 : ∀ j : Fin J, T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (w781243 j (2 * s)) (le_trans le_add_self (w424931 j))
  have w688553 : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.w857491 s n)).toReal +
      (T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.w857491 (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (w781243 j s) (w896599 j)]
    exact ENNReal.toReal_mono (w781243 j _) (w424931 j)
  have w591984 : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => w896599 j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => w896599 j)) hsum
  have w035530 := w697026 b hE hn hon w425667 G v hP.pos J k hs
  have w167635 : ∀ j : Fin J, v918804 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - v918804 b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j))).toReal := by
    intro j
    have h := w688553 j
    simp only [v918804, lam]
    rw [← w233997]
    change _ - (T.rel (Γ.map (ev j)) (T.w857491 (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.w857491 s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (v918804 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - v918804 b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j))).toReal) := Finset.sum_le_sum fun j _ => w167635 j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.w857491 (2 * s) n).v663963 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := w035530
        nlinarith

end w883580.Field.w682013
