import P.M26681
import P.M44677
import P.M22661

noncomputable section

namespace w439130.w893729.w135607

open Module w902588

namespace v494048

theorem w246497 {s u c : ℝ} (h : ∀ n : ℕ, s * n ^ 2 ≤ u * n ^ 2 + c * (n + 1)) : s ≤ u := by
  by_contra hs
  have hd : 0 < s - u := sub_pos.mpr (not_le.mp hs)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |c| / (s - u))
  rw [div_lt_iff₀ hd] at hn
  have h1 := h (n + 1)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : c * (n + 1 + 1) ≤ |c| * (2 * (n + 1)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have h3 := mul_lt_mul_of_pos_right (show 2 * |c| < (n + 1) * (s - u) by linarith) (show (0 : ℝ) < n + 1 by linarith)
  push_cast at h1
  linarith

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem w305471 {ν : w267866 L t → F → NNReal} {V : Submodule Ω F} (h0 : w180682 ν (⊥ : Submodule Ω F) = 0)
    (hV : 0 < finrank Ω V) {η a₀ : ℝ} (hη : 0 < η) (h : w961709 ν V a₀) : ∃ a ≤ a₀, w961709 ν V a ∧ ¬w961709 ν V (a - η) := by
  by_contra hc
  push Not at hc
  have all : ∀ n : ℕ, w961709 ν V (a₀ - n * η) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have := hc _ (sub_le_self _ (by positivity)) ih
      convert this using 1
      push_cast
      ring
  have r : (0 : ℝ) < η * finrank Ω V := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((w180682 ν V + a₀ * finrank Ω V) / (η * finrank Ω V))
  have := all n ⊥ bot_le
  rw [div_lt_iff₀ r] at hn
  rw [h0, finrank_bot] at this
  push_cast at this
  linarith

theorem w863361 {ν : w267866 L t → F → NNReal} {V : Submodule Ω F} [FiniteDimensional Ω V] {a a' : ℝ} (h : w961709 ν V a)
    (ha : a ≤ a') : w961709 ν V a' := fun W hW => by
  have r : (finrank Ω W : ℝ) ≤ finrank Ω V := by exact_mod_cast Submodule.finrank_mono hW
  have := h W hW
  nlinarith

theorem w634208 {ν : w267866 L t → F → NNReal} {U V : Submodule Ω F} [FiniteDimensional Ω V] {a η : ℝ} (hη : 0 ≤ η)
    (h : w961709 ν V a) (hU : U ≤ V) (hd : w180682 ν V - w180682 ν U ≤ -((a - η) * (finrank Ω V - finrank Ω U))) :
    w961709 ν U (a + η * finrank Ω V) := fun W hW => by
  have := Submodule.finiteDimensional_of_le hU
  rcases hW.eq_or_lt with rfl | hW'
  · simp
  have r : (finrank Ω W : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hW'
  have h1 := h W (hW.trans hU)
  have h2 : 0 ≤ η * finrank Ω U := by positivity
  have h3 := mul_le_mul_of_nonneg_left r (show 0 ≤ η * finrank Ω V by positivity)
  linarith

variable (C : v861911 L F t)

structure v479324 : Prop where
  cl : w325526
  two : 2 ≤ w236986 Ω F
  dl : w359346 L t F F F
  ad : ∀ n ≥ (1 : ℤ), w092911 (C.ν n) (w169090 Ω (n • C.X.K))
  bot : ∀ n ≥ (1 : ℤ), w180682 (C.ν n) (⊥ : Submodule Ω F) = 0
  mul : ∀ b, ∀ n ≥ (0 : ℤ), ∀ q ∈ w169090 Ω C.X.K, ∀ q' ∈ w169090 Ω (n • C.X.K),
    C.ν (n + 1) b (q * q') ≤ C.ν 1 b q * C.ν n b q'
  deg : ∀ n ≥ (1 : ℤ), w180682 (C.ν n) (w169090 Ω (n • C.X.K)) = C.la + n * (n - 1) / 2 * C.w488808

structure w767388 (m : ℤ) (B : v211053 Ω F) (c : ℝ) : Prop where
  one : 1 ≤ m
  le : B ≤ m • C.X.K
  deg : 6 * (w236986 Ω F : ℤ) - 6 ≤ B.v957260
  w301740 : w961709 (C.ν m) (w169090 Ω B) c

def v813164 (D : v211053 Ω F) (a : ℝ) : Prop := ∀ m B c, w767388 C m B c → w767388 C (m + 1) (B + D) (c + a)

def w524132 (D : v211053 Ω F) (s : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, s * n ^ 2 ≤ 2 * w180682 (C.ν (3 + n)) (w169090 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) + c * (n + 1)

variable {C}

theorem w524132.mono {D : v211053 Ω F} {s s' : ℝ} (h : w524132 C D s) (hs : s' ≤ s) : w524132 C D s' :=
  h.imp fun _ hc n => (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hc n)

theorem v813164.v480059 {D B : v211053 Ω F} {a c : ℝ} {m : ℤ} (h : v813164 C D a) (hB : w767388 C m B c) (n : ℕ) :
    w767388 C (m + n) (B + (n : ℤ) • D) (c + n * a) := by
  induction n with
  | zero => simpa using hB
  | succ n ih =>
    convert h _ _ _ ih using 1
    · push_cast
      ring
    · push_cast
      module
    · push_cast
      ring

variable [w030724 Ω F] (h : v479324 C)
include h

theorem v479324.v001741 {V : Submodule Ω F} {D : v211053 Ω F} {a : ℝ} (hV : V ≠ ⊥) (hF : v810589 V D) (hD : D ≤ C.X.K)
    (hN : w961709 (C.ν 1) V a) : v813164 C D a := fun m B c hB => by
  have d0 := w073840 h.cl (ne_bot_of_le_ne_bot hV hF.1)
  have d1 := w946431 hD
  have d2 := hB.deg
  have d3 := h.two
  have m1 := hB.one
  rw [h.cl.w350606] at d1
  have le : B + D ≤ (m + 1) • C.X.K := by
    rw [add_smul, one_smul]
    exact add_le_add hB.le hD
  refine ⟨by omega, le, by rw [v211053.w763942]; omega, ?_⟩
  have e : Submodule.map₂ (LinearMap.mul Ω F) V (w169090 Ω B) = w169090 Ω (B + D) := by
    rw [← Submodule.mul_eq_map₂, hF.mul h.cl C.X (by omega), add_comm]
  have hK := hF.1.trans (w916034 h.cl.w335429 hD)
  have hm := w916034 h.cl.w335429 hB.le
  rw [← e, add_comm c]
  exact h.dl.tensor _ _ _ _ _ _ _ _ (h.dl.sub _ _ _ (h.ad 1 le_rfl) (by rwa [one_smul])) (h.dl.sub _ _ _ (h.ad m m1) hm)
    (h.dl.sub _ _ _ (h.ad (m + 1) (by omega)) (e ▸ w916034 h.cl.w335429 le))
    (fun b v w573381 v' hv' => h.mul b m (by omega) v (hK w573381) v' (hm hv')) hN hB.w301740

theorem v479324.v395425 : ∃ c, w767388 C 3 ((3 : ℤ) • C.X.K) c :=
  (h.dl.bounded _ _ (h.ad 3 (by norm_num))).imp fun _ hc =>
    ⟨by norm_num, le_rfl, by rw [v211053.w276862, h.cl.w350606]; omega, hc⟩

theorem v479324.v301926 {B : v211053 Ω F} (hB : 6 * (w236986 Ω F : ℤ) - 6 ≤ B.v957260) :
    (finrank Ω (w169090 Ω B) : ℝ) = B.v957260 + 1 - w236986 Ω F := by
  have := h.two
  exact_mod_cast h.cl.w556807 Ω F B (by omega)

theorem v479324.v929462 {D : v211053 Ω F} {a : ℝ} (hD : v813164 C D a) : w524132 C D (-(2 * D.v957260 * a)) := by
  obtain ⟨c, hc⟩ := h.v395425
  refine ⟨2 * (|c * D.v957260 + a * (5 * w236986 Ω F - 5)| + |c * (5 * w236986 Ω F - 5)|), fun n => ?_⟩
  have g := hD.v480059 hc n
  have k := g.w301740 ⊥ bot_le
  rw [h.bot _ g.one, finrank_bot, h.v301926 g.deg, v211053.w763942, v211053.w276862, v211053.w276862, h.cl.w350606] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (c * D.v957260 + a * (5 * w236986 Ω F - 5))) n0,
    le_abs_self (c * (5 * w236986 Ω F - 5)), abs_nonneg (c * D.v957260 + a * (5 * w236986 Ω F - 5)),
    mul_nonneg (abs_nonneg (c * (5 * w236986 Ω F - 5))) n0]

theorem v479324.v791119 {D D' : v211053 Ω F} {a a' s : ℝ} (hD : v813164 C D a) (hD' : v813164 C D' a') (le : D ≤ D')
    (hs : w524132 C D s) : w524132 C D' (s - (D'.v957260 - D.v957260) * (a + a')) := by
  obtain ⟨c, hc⟩ := h.v395425
  obtain ⟨c', hs⟩ := hs
  have key : ∀ (j i n : ℕ), n = i + j → w180682 (C.ν (3 + n)) (w169090 Ω ((3 : ℤ) • C.X.K + (n : ℤ) • D)) -
      (D'.v957260 - D.v957260) * (c * j + a * (i * j + j * (j - 1) / 2) + a' * (j * (j + 1) / 2)) ≤
      w180682 (C.ν (3 + n)) (w169090 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + (j : ℤ) • D')) := fun j => by
    induction j with
    | zero =>
      rintro i n rfl
      simp
    | succ j ih =>
      intro i n hn
      have k := ih (i + 1) n (by omega)
      have g := hD'.v480059 (hD.v480059 hc i) (j + 1)
      have g' := hD'.v480059 (hD.v480059 hc (i + 1)) j
      have k' := g.w301740 _ (w916034 h.cl.w335429 (D := (3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D') (by
        rw [← sub_nonneg]
        convert sub_nonneg.mpr le using 1
        push_cast
        module))
      rw [h.v301926 g.deg, h.v301926 g'.deg, show (3 : ℤ) + i + (j + 1 : ℕ) = 3 + n by omega] at k'
      simp only [v211053.w763942, v211053.w276862] at k'
      generalize w180682 (C.ν (3 + n)) (w169090 Ω ((3 : ℤ) • C.X.K + ((i + 1 : ℕ) : ℤ) • D + (j : ℤ) • D')) = x at k k'
      generalize w180682 (C.ν (3 + n)) (w169090 Ω ((3 : ℤ) • C.X.K + (i : ℤ) • D + ((j + 1 : ℕ) : ℤ) • D')) = y at k' ⊢
      push_cast at k k' ⊢
      linarith
  refine ⟨c' + |(D'.v957260 - D.v957260) * (2 * c - a + a')|, fun n => ?_⟩
  have k := key n 0 n (by omega)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [Nat.cast_zero, zero_smul, add_zero] at k
  linarith [hs n, mul_le_mul_of_nonneg_right (le_abs_self ((D'.v957260 - D.v957260) * (2 * c - a + a'))) n0,
    abs_nonneg ((D'.v957260 - D.v957260) * (2 * c - a + a'))]

omit [w030724 Ω F] in
theorem v479324.top {s : ℝ} (hs : w524132 C C.X.K s) : s ≤ C.w488808 := by
  obtain ⟨c, hs⟩ := hs
  refine w246497 (c := c + |5 * C.w488808| + |2 * C.la + 6 * C.w488808|) fun n => ?_
  have k := hs n
  rw [← add_smul, h.deg _ (by omega)] at k
  push_cast at k
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (5 * C.w488808)) n0, le_abs_self (2 * C.la + 6 * C.w488808),
    abs_nonneg (5 * C.w488808), mul_nonneg (abs_nonneg (2 * C.la + 6 * C.w488808)) n0]

theorem v479324.v113546 (r : ℕ) : ∀ (V : Submodule Ω F) (D : v211053 Ω F), finrank Ω V = r → V ≠ ⊥ → v810589 V D → D ≤ C.X.K →
    ∀ η > (0 : ℝ), ∀ a₀, w961709 (C.ν 1) V a₀ → ∃ a ≤ a₀ + η, w961709 (C.ν 1) V a ∧ ∃ D₁ ≤ D, ∃ a₁ ≤ a, 0 ≤ D₁.v957260 ∧
      v813164 C D₁ a₁ ∧ w524132 C D (-(2 * D.v957260 * a) + 4 * (w180682 (C.ν 1) V + r * a) - 2 * (a - a₁) - η) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro V D hr hV hF hD η hη a₀ h₀
  have := h.cl.w581873 Ω F D
  have := Submodule.finiteDimensional_of_le hF.1
  have w575353 : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (4 * r * (r + 2) + r + 1) :=
    ⟨η / (4 * r * (r + 2) + r + 1), by positivity, by field_simp⟩
  have e1 : 0 ≤ e * r := by positivity
  have e2 : 0 ≤ e * r ^ 2 := by positivity
  obtain ⟨a, a0, a1, a2⟩ := w305471 (h.bot 1 le_rfl)
    (Nat.pos_of_ne_zero fun e => hV (Submodule.finrank_eq_zero.mp e)) e0 h₀
  unfold w961709 at a2
  push Not at a2
  obtain ⟨U, u1, w780697⟩ := a2
  by_cases hU : U = ⊥
  · have m := h.v001741 hV hF hD a1
    refine ⟨a, by linarith, a1, D, le_rfl, a, le_rfl, w073840 h.cl (ne_bot_of_le_ne_bot hV hF.1), m,
      (h.v929462 m).mono ?_⟩
    rw [hU, h.bot 1 le_rfl, finrank_bot, hr] at w780697
    push_cast at w780697
    linarith
  have lt : finrank Ω U < r :=
    hr ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne u1 (by rintro rfl; simp at w780697))
  obtain ⟨E, w694113, w033666⟩ := w326135 h.cl hU (u1.trans hF.1)
  obtain ⟨b, w277002, w747348, D₁, d1, a₁, d2, d3, w485701, w531433⟩ :=
    ih _ lt U E rfl hU w033666 (w694113.trans hD) e e0 _ (w634208 e0.le a1 u1 w780697.le)
  rw [hr] at w277002 w780697
  have n := w863361 a1 (show a ≤ a + e * r + e by linarith)
  refine ⟨a + e * r + e, by linarith, n, D₁, d1.trans w694113, a₁, d2.trans w277002, d3, w485701,
    (h.v791119 (h.v001741 hU w033666 (w694113.trans hD) w747348) (h.v001741 hV hF hD n) w694113 w531433).mono ?_⟩
  have c1 := w355127 h.cl C.X hV hF.1 hD
  have c2 := w355127 h.cl C.X hU w033666.1 (w694113.trans hD)
  have w915672 : (4 * finrank Ω U - 2 : ℝ) ≤ D.v957260 + E.v957260 := by
    have : 4 * (finrank Ω U : ℤ) - 2 ≤ D.v957260 + E.v957260 := by omega
    exact_mod_cast this
  have w905775 := mul_le_mul_of_nonneg_right w915672 (sub_nonneg.mpr w277002)
  have w383179 : 0 ≤ e * (r + 2) * finrank Ω U := by positivity
  linarith

theorem v479324.v739766 : 4 * (w236986 Ω F - 1) * C.la ≤ w236986 Ω F * C.w488808 := by
  have g2 : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast h.two
  have hr := w975859 h.cl C.X
  have hV : w169090 Ω C.X.K ≠ ⊥ := (v607591 h.cl).mpr (by have := h.two; omega)
  obtain ⟨D, hD, hF⟩ := w326135 h.cl hV le_rfl
  obtain rfl : C.X.K = D := by
    by_contra hn
    obtain ⟨P, hP⟩ := not_forall.mp fun hp => hn (le_antisymm (Finsupp.le_def.mpr hp) hD)
    have c1 := w355127 h.cl C.X hV hF.1 hD
    have c2 := w946431 (A := D) (B := C.X.K - Finsupp.single P 1) (Finsupp.le_def.mpr fun Q => by
      classical
      have := Finsupp.le_def.mp hD Q
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with e
      · subst e
        omega
      · omega)
    rw [w590406, h.cl.w350606] at c2
    omega
  have ad := h.ad 1 le_rfl
  have dg := h.deg 1 le_rfl
  rw [one_smul] at ad dg
  obtain ⟨a₀, h₀⟩ := h.dl.bounded _ _ ad
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > (0 : ℝ), η = e * (w236986 Ω F - 1) :=
    ⟨η / (w236986 Ω F - 1), div_pos hη (by linarith), by rw [div_mul_cancel₀ _ (by linarith)]⟩
  obtain ⟨a, -, a1, D₁, d1, a₁, d2, d3, w485701, w531433⟩ := h.v113546 _ _ _ hr hV hF le_rfl e e0 a₀ h₀
  have w456038 := h.top w531433
  have w475049 := h.top (h.v791119 w485701 (h.v001741 hV hF le_rfl a1) d1 (h.v929462 w485701))
  rw [h.cl.w350606] at w456038 w475049
  rw [dg] at w456038
  push_cast at w456038 w475049
  have w303567 := mul_le_mul_of_nonneg_left w456038 (show (0 : ℝ) ≤ w236986 Ω F - 1 by linarith)
  have w824431 := mul_nonneg (show (0 : ℝ) ≤ D₁.v957260 by exact_mod_cast d3) (sub_nonneg.mpr d2)
  linarith

end v494048

theorem w702164 (w537204 : w032377) (hN : w845019) : w791292 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C
  obtain ⟨n1, w570428, w074350⟩ := hN L Ω F t hB hg C
  have R : ∀ n : ℤ, C.X.R n 0 = w169090 Ω (n • C.X.K) := fun n => by rw [Frame.R, add_zero]
  have ad : ∀ n ≥ (1 : ℤ), w092911 (C.ν n) (w169090 Ω (n • C.X.K)) := fun n hn => by
    rw [← R]
    rcases hn.eq_or_lt with rfl | hn
    exacts [n1, (w537204.w614348 L Ω F t hB hg C n hn).1]
  refine v494048.v479324.v739766 ⟨w537204.w482450, hg, w537204.w246212.degree L Ω t hB F F F, ad,
    fun n hn => (w537204.w268020 L Ω t hB F _ _ 0 (ad n hn)).1, fun b n hn q hq q' hq' => ?_, fun n hn => ?_⟩
  · rw [add_comm]
    exact ((w880667.w249069 ⟨w537204.w482450, w537204.w246212, w537204.w290733⟩ w537204.loc w537204.nodal w537204.form.w460837 L Ω F t hB hg C b 1
      zero_le_one).2 n hn q (by rwa [R, one_smul]) q' (by rwa [R])).2
  · rw [← R, w074350 n hn, w570428, v861911.w488808]
    ring

end w439130.w893729.w135607
