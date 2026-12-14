module
public import P.M23050
public import P.M74242
public import P.M48550
public import P.M62551
public import P.M89781
public import P.M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem w602419 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (hb : w883580.w849085 n b) :
    w883580.w849085 n (a + b) := by
  obtain ⟨w960052, ⟨A, hA⟩, w725928, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, w122257, hzb⟩ := hb
  refine ⟨fun j => (w960052 j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (w725928 j μ) (w122257 j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem w417758 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem w563832 {a b : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (hb : w779923.w616240 b) :
    w779923.w616240 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem w315273 {a : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (t : ℝ≥0) :
    w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem w610192 {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem w089675 {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (w654594 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w337249 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have w180663 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have w260099 : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem w977959 (u : w.A.M.F) : w381257 Finset.univ (fun _ : Unit => u) = u := by
  unfold w381257
  simp [w360789]

private theorem w984131 {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (hX' : w369767 X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ w816920 w.A X') (hc : c ∈ w816920 w.A X') (ha : v050344 Z a)
    (hd : v050344 Z d) : w530770 (b ⊞₂ a) (c ⊞₂ d) = w530770 b c + w530770 a d := by
  have hF : w380137 (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := w890687 (W := w.A.tow058570) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => w471628 w.A X') (fun _ y hy => ⟨w518011 hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [w977959] using h


private theorem w411061 {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (hX' : w369767 X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (w010438 : B ∈ w816920 w.A X') (w591178 : C ∈ w816920 w.A X') (w427552 : v050344 Z A)
    (w900527 : v050344 Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ w816920 w.A X' := (w471628 w.A X').box _ w010438 _ w591178
  have w427920 : v050344 Z (A ⊞₂ D) := w849039.w005887 w427552 w900527
  rw [w661912 A B]
  have w506250 : w530770 (B ⊞₂ A) (C ⊞₂ D) = w530770 B C + w530770 A D := w984131 hX' hI w010438 w591178 w427552 w900527
  have w399418 : w530770 (B ⊞₂ A) (B ⊞₂ A) = w530770 B B + w530770 A A := w984131 hX' hI w010438 w010438 w427552 w427552
  have w553115 : w530770 (C ⊞₂ D) (C ⊞₂ D) = w530770 C C + w530770 D D := w984131 hX' hI w591178 w591178 w900527 w900527
  have w207093 : w530770 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      w530770 (B ⊞₂ C) (B ⊞₂ C) + w530770 (A ⊞₂ D) (A ⊞₂ D) := w984131 hX' hI cN cN w427920 w427920
  have w184977 : w530770 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = w530770 (B ⊞₂ C) B + w530770 (A ⊞₂ D) A :=
    w984131 hX' hI cN w010438 w427920 w427552
  have w558962 : w530770 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = w530770 (B ⊞₂ C) C + w530770 (A ⊞₂ D) D :=
    w984131 hX' hI cN w591178 w427920 w900527
  have hRT := w903466.w828581 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := w903466.w909958 B C
  have w253057 := w903466.w909958 A D
  have w905124 := w903466.w909958 (B ⊞₂ A) (C ⊞₂ D)
  have w674330 := w903466.w828581 B B C
  have w399631 := w903466.w828581 C B C
  have w514551 := w903466.w828581 A A D
  have w532452 := w903466.w828581 D A D
  have w456038 := w903466.w044525 (B ⊞₂ C) B
  have w475049 := w903466.w044525 (B ⊞₂ C) C
  have w303567 := w903466.w044525 (A ⊞₂ D) A
  have w824431 := w903466.w044525 (A ⊞₂ D) D
  have w353047 := w903466.w044525 C B
  have w629055 := w903466.w044525 D A
  have w839076 := w903466.w044525 ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := w903466.w206583 (B ⊞₂ A)
  have s2 := w903466.w206583 (C ⊞₂ D)
  have w624511 := w903466.w206583 ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have w886459 := w903466.w206583 (B ⊞₂ C)
  have w407511 := w903466.w206583 (A ⊞₂ D)
  have w215507 := w903466.w206583 A
  have w550863 := w903466.w206583 B
  have w228407 := w903466.w206583 C
  have w092168 := w903466.w206583 D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [w903466.v758105]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem w350648 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w890194 : w551197 w sc q p} {w735937 : w551197 w sc q ((1 - lam) • g)} {ζ : w551197 w sc q (p + (1 - lam) • g)}
    (w637320 : w648824.w464626 w890194) (w031326 : w648824.w464626 w735937) (hζ : w648824.w464626 ζ) {Z : w131897 → ZMod q} (w512847 : w369767 Z) :
    dist (w890194.Y Z ⊞₂ w735937.Y Z) (ζ.Y Z) ≤ w648824.v670591 sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.w321324
  obtain ⟨w504903, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.w131021 j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have w114934 := w417758 sg (1 - lam)
  have w717371 := w315273 tg (1 - lam)
  have w995779 := w602419 sp w114934
  have tsum := w563832 w504903 w717371
  have S0 := H.w746093 p sp w504903 hp
  have S1 := H.w746093 ((1 - lam) • g) w114934 w717371 (fun j μ => by simpa using hcg j μ)
  have w649985 := H.w746093 (p + (1 - lam) • g) w995779 tsum (fun j μ => by simpa using key j μ)
  have w831177 := H.w746093 ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (w417758 w995779 _)
    (w315273 tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact w610192 (hp j μ) (hcg j μ))
  have w005260 := H.w746093 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (w417758 (w602419 w995779 sp) _) (w315273 (w563832 tsum w504903) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact w610192 (key j μ) (hp j μ))
  have w672972 := H.w746093 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (w417758 (w602419 w995779 w114934) _) (w315273 (w563832 tsum w717371) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact w610192 (key j μ) (hcg j μ))
  have w754179 : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans w754179 H.w350050.1
  obtain ⟨Q, w307765, hQq, w328297, w109546⟩ := w089675 (q := q) w944431 H.w147868 H.w654594
  haveI : NeZero Q := ⟨w307765.ne'⟩
  obtain ⟨w496768, w677158⟩ := w831177.2.1
  obtain ⟨w730114, w105318⟩ := w005260.2.1
  obtain ⟨w250128, w013596⟩ := w672972.2.1
  have w752278 := w920300.w648824.w875856 hQq w109546 H.w350050 (S0.1 Q w328297 w109546).some (S1.1 Q w328297 w109546).some
    (w649985.1 Q w328297 w109546).some (w831177.1 Q w328297 w109546).some w677158 (w005260.1 Q w328297 w109546).some w105318
    (w672972.1 Q w328297 w109546).some w013596 w637320 w031326 hζ
  exact w752278 Z w512847

theorem w867305 (H : v232698 w sc w779923 q q' p g g' top lam)
    {w890194 : w551197 w sc q p} {w846571 : w551197 w sc q' ((1 - lam) • g')} {w735937 : w551197 w sc q ((1 - lam) • g)}
    {ζ : w551197 w sc q (p + (1 - lam) • g)}
    (w637320 : w648824.w464626 w890194) (w155733 : w648824.w464626 w846571) (w031326 : w648824.w464626 w735937) (hζ : w648824.w464626 ζ)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, v050344 Z v → v.v463997 = 0 →
      w530770 (w890194.Y Z ⊞₂ lam • w851296 w.A.tow058570 X' ⊞₂ (w846571.Y X' ⊞₂ w735937.Y Z)) v ≤ w530770 (ζ.Y Z) v + w648824.v670591 sc 2 * w225675 v := by
  classical
  intro v w573381 w443876
  have w512847 : w369767 Z := w063112.w812984 w437781
  have hX' : w369767 X' := w063112.w949131 w437781
  have hI : Indep X' Z := (((w250976).1 w437781).2.2).symm
  set A := w890194.Y Z with w948971
  set B := lam • w851296 w.A.tow058570 X' with w332491
  set C := w846571.Y X' with w517777
  set D := w735937.Y Z with w134855
  have K := w471628 w.A X'
  have w010438 : B ∈ w816920 w.A X' := ⟨w849039.w979112 (w866599 hX'.1) lam, w920300.w889322.w187570 lam X' hX'⟩
  have w591178 : C ∈ w816920 w.A X' := ⟨w846571.fix X' hX', w846571.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ w816920 w.A X' := K.box _ w010438 _ w591178
  have w427552 : v050344 Z A := w890194.fix Z w512847
  have w900527 : v050344 Z D := w735937.fix Z w512847
  have w427920 : v050344 Z (A ⊞₂ D) := w849039.w005887 w427552 w900527
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := w411061 hX' hI w010438 w591178 w427552 w900527
  have w728137 : w530770 (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = w530770 (A ⊞₂ D) v := by
    rw [hT]
    have h := w984131 hX' hI cN K.zero w427920 w573381
    have h0 : w530770 (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [w903466.w530770, w903466.w225675]
    rw [w661912 (0 : w.A.M.F) v, w360789, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ w648824.v670591 sc 2 := w350648 H w637320 w031326 hζ w512847
  have hlip := w903466.w000746 v (A ⊞₂ D) (ζ.Y Z)
  have hn := w903466.w603083 v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [w728137, w903466.w044525 (A ⊞₂ D) v, w903466.w044525 (ζ.Y Z) v]
  linarith [mul_comm (w225675 v) (w648824.v670591 sc 2)]

end w920300.v193216.w523470.w405892
