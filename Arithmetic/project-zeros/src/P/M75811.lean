module

public import P.M80458
public import P.M68555
public import P.M84813
public import P.M44247
public import P.M42479
public import P.M72875
public import P.M74183
public import P.M59972
public import P.M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w517095
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w605544

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem w415417 (E : w541013 L) (hcR : 2 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hW := E.w654594.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have w813904 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w384177 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ w813904 hcR).trans hW.2.2.2.1
  have w206306 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ w813904) w384177
  have w787792 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w983297 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ w206306 (by norm_num)).trans w787792
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ w813904 (by norm_num)
  have w874779 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.w982104) _
    exact_mod_cast (h1.le.trans h2)
  have w958299 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have w607208 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w814361 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul w607208 (w384177.trans w983297) (by positivity) E.sc.w282656.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.w487912]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.w487912], w983297, w206306⟩

theorem w253416 {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (w224024 : 16 * d ≤ τ * Υ) (w053036 : 1 ≤ Υ)
    (hq : 0 < q) (w480260 : q - Ω ≤ p) (hp : 0 ≤ p) (w464412 : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left w480260 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right w224024 hp
  have w694113 : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have w033666 : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left w464412 hτ.le
  linear_combination e1 + e2 / 16 + w694113 / 16 + w033666 / 16

theorem w800445 {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (w224024 : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (w082701 : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left w082701 hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right w224024 hq
  have w033666 : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + w033666 / 16

theorem w671802 {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (w971163 : 0 ≤ lo) (w053036 : 100 ≤ Υ) (w415551 : y * Υ ^ 2 ≤ q)
    (w480260 : q - Ω ≤ p) (w464412 : p * Υ ^ 2 ≤ q) (hq : 0 < q) (w286259 : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have w280692 : 0 ≤ Υ := by linarith
    have w849440 : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo w280692) hy
      exact this.trans w415551
    have w907708 : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right w849440 w280692
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right w480260 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + w464412 + f2
    exact le_of_mul_le_mul_right (e1.trans e2) w907708
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, w971163⟩)
    linarith

end w920300.w541013.w517095

namespace w920300.w541013.w714452
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w605544 w517095

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w858673 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.w267190 m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q), E.v886155 m r q →
        q * E.Υ ≤ E.top → w369767 X →
        ∃ Y : w131897 → w778835 E.w.D E.top, w369767 Y ∧ v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r X o) ≤ E.sc.τ / 16 ∧
          dist (E.v153280 a q X) (E.v153280 a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := w173761.v193183 (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm w677183 hmn ha hr hRT q _ X hs w077494 hX
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.w229224 := hE.1
  have w881168 : E.v364617 7 := hE.mono (by omega)
  have w083329 : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.w982104) r
  haveI : NeZero (E.P ^ r) := ⟨w083329.ne'⟩
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    exact_mod_cast hr.trans (w329684.trans (Nat.le_ceil _))
  obtain ⟨w224024, w390420, w983297, w206306⟩ := w415417 E (by omega) hZT
  have w747623 : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have w406732 : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have w367671 : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) w077494
  obtain ⟨Ω, w960449⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have w490497 : Ω ≤ q := w960449 ▸ Nat.mul_div_le q _
  have w480260 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q w083329
    rw [w960449]; linarith
  have w286259 : 0 < Ω := w960449 ▸ Nat.mul_pos w083329 (Nat.div_pos w406732 w083329)
  have w989200 : E.P ^ r ∣ Ω := w960449 ▸ Dvd.intro _ rfl
  have w781313 : Ω ≤ E.top := w490497.trans w367671
  obtain ⟨M, w357003⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have w889180 : Ω * M ≤ E.top := w357003 ▸ Nat.mul_div_le _ _
  have w042061 : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top w286259
    rw [w357003]; linarith
  have w646646 : 0 < M := w357003 ▸ Nat.div_pos w781313 w286259
  haveI : NeZero Ω := ⟨w286259.ne'⟩
  haveI : NeZero M := ⟨w646646.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos w286259 w646646).ne'⟩
  have w940322 : E.P ^ r ∣ E.top := pow_dvd_pow _ w578864
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have w204503 : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast w480260
    linarith
  have w570521 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have w349462 : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast w077494
  have w761847 : (Ω : ℝ) ≤ q := by exact_mod_cast w490497
  have w770705 : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast w042061
    linarith
  have w008460 : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have w280692 : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have w903190 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    w253416 w579870 E.sc.w282656 w224024 (by linarith) hqr w204503 w903190 w570521
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    w800445 w579870 E.sc.w282656 w224024 hqr.le w008460 (w770705.trans w761847) w349462
  have w975388 : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    w671802 w983297 (by linarith) w390420 hs.1 w204503 w570521 hqr (Nat.cast_nonneg _)
  have w665042 : w668408 E.w E.sc m q :=
    w704526 E w881168 (Nat.pos_of_ne_zero (NeZero.ne q)) w367671 (w975388.trans w761847)
  have w571670 : w668408 E.w E.sc m Ω := w704526 E w881168 w286259 w781313 w975388
  have w548961 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ w646646
  have w792515 : w668408 E.w E.sc m (Ω * M) :=
    w704526 E w881168 (Nat.mul_pos w286259 w646646) w889180 (w975388.trans (by exact_mod_cast w548961))
  have w061939 : w668408 E.w E.sc m E.top :=
    w704526 E w881168 (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (w975388.trans (by exact_mod_cast w781313))
  obtain ⟨w700772, _, _, f₁, hf₁⟩ := v476373.w357400 (D := E.w.D) w490497
  obtain ⟨w938284, _, _, f₂, hf₂⟩ := v476373.w017396 (D := E.w.D) w889180
  obtain ⟨G, hG, hind⟩ := v476373.w161858 (fun _ : Fin 1 => X) (fun _ => hX.1)
    (w700772 × (w778835 E.w.D M × (w938284 × w778835 E.w.D (E.w430760 r))))
  have w162600 : w369767 (v908891 X G) :=
    w181844.w291054 hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (w181844.w656511 G))
  have w896458 : w369767 (v908891 (v908891 X (fun o => (G o).1)) (fun o => (G o).2)) :=
    w063112.w523873 w162600 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨w405431, w605465⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) w896458
  set w110366 : w131897 → w778835 E.w.D Ω := fun o => f₁ (X o) (G o).1 with w911548
  set V : w131897 → w778835 E.w.D M := fun o => (G o).2.1 with hV
  set H : w131897 → w778835 E.w.D (E.w430760 r) := fun o => (G o).2.2.2 with hH
  have w770302 : w369767 (v908891 (v908891 (w173761.lift w110366 V) (fun o => (G o).2.2.1)) H) :=
    w063112.w523873 w405431 ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (w857616 E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨w968282, w776315⟩ := hf₂ (w173761.lift w110366 V) (fun o => (G o).2.2.1) H w770302
  set w136728 : w131897 → w778835 E.w.D E.top := fun o => f₂ (w173761.lift w110366 V o) (G o).2.2.1 with w393951
  have w186306 : w369767 (v908891 V (v908891 w110366 H)) := by
    let e : w778835 E.w.D Ω × (w778835 E.w.D M × (w938284 × w778835 E.w.D (E.w430760 r))) ≃
        (w778835 E.w.D M × (w778835 E.w.D Ω × w778835 E.w.D (E.w430760 r))) × w938284 :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact w063112.w812984 (E' := fun o => (G o).2.2.1) (w063112.w523873 w405431 e)
  have w014840 : w369767 (v908891 w110366 H) := w063112.w949131 w186306
  have w853212 : w369767 w110366 := w063112.w812984 w014840
  have hLU : w369767 (w173761.lift w110366 V) := w063112.w812984 (w063112.w812984 w770302)
  have w016864 : w369767 w136728 := w063112.w812984 w968282
  set w220291 : w131897 → w778835 E.w.D E.top := E.w302592 r w110366 H E.top with hXs
  have w334336 : w369767 w220291 := w464910 E r w578864 w989200 w110366 H w014840
  have w963278 : w704569 w220291 (v908891 w110366 H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.v163401 r w110366 ω j = E.v163401 r w110366 ω' j := fun j => by rw [w007417, w007417, h1]
    funext j
    simp only [w220291, w541013.w302592, hres j, h2]
  have hres : v780494 (fun o => E.v163401 r w220291 o ≠ E.v163401 r X o) ≤ E.sc.τ / 16 := by
    refine (w181844.w344807 (fun o w713276 => ?_)).trans (w605465.trans hA)
    by_contra hc
    push_neg at hc
    exact w713276 ((w036189 E r w578864 w110366 H o).trans (w957487 E r w110366 X o hc))
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm, hmn, E.g, E.w654594, E.w989337, ha⟩
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.w282656]
  have w826840 : dist (E.v153280 a q X) (E.v153280 a Ω w110366) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.w429674 _ _).trans (E.ℛ.w561136 hc1 w630299 w665042 w571670 hX w853212 ?_)
    refine (w181844.w344807 (fun o w713276 => ?_)).trans (w605465.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact w713276 (w824956 E X w110366 o (fun j => (hc j).symm))
  have w237190 : dist (E.v153280 a (Ω * M) (w173761.lift w110366 V)) (E.v153280 a E.top w136728) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.w429674 _ _).trans (E.ℛ.w561136 hc1 w630299 w792515 w061939 hLU w016864 ?_)
    refine (w181844.w344807 (fun o w713276 => ?_)).trans (w776315.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact w713276 (w824956 E _ w136728 o (fun j => (hc j).symm))
  have hstop : E.v886155 m r E.top := ⟨hs.1.trans (by exact_mod_cast w367671), hs.2.1.trans w367671, Or.inr rfl⟩
  have w561876 := hRT hstop w136728 H w968282
  have w840436 : w369767 (E.w815037 r w136728 H) := w464910 E r w578864 w940322 w136728 H w968282
  have w121598 : dist (E.v153280 a E.top (E.w815037 r w136728 H)) (E.v153280 a E.top w220291) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.w429674 _ _).trans (E.ℛ.w561136 hc1 w630299 w061939 w061939 w840436 w334336 ?_)
    refine (w181844.w344807 (fun o w713276 => ?_)).trans (w776315.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.v163401 r w136728 o = E.v163401 r w110366 o :=
      (w957487 E r w136728 (w173761.lift w110366 V) o hc).trans (w381340 E r w989200 w110366 V o)
    have w789555 : E.w815037 r w136728 H o = w220291 o := by
      funext j
      simp only [w220291, w541013.w815037, w541013.w302592, hr']
    exact w713276 (by simp only [v690086.w178017.w623945, w789555])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := w276402 E (by omega) hZT
  have w441559 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := w276402 E (by omega) hZT
  have w934531 : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w337904 : dist (E.v153280 a (Ω * M) (w173761.lift w110366 V)) (E.v153280 a E.top w220291) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.v153280 a (Ω * M) (w173761.lift w110366 V)) (E.v153280 a E.top w220291)
        ≤ dist (E.v153280 a (Ω * M) (w173761.lift w110366 V)) (E.v153280 a E.top w136728) +
            dist (E.v153280 a E.top w136728) (E.v153280 a E.top (E.w815037 r w136728 H)) +
            dist (E.v153280 a E.top (E.w815037 r w136728 H)) (E.v153280 a E.top w220291) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := w636426 w934531 k₁
  have hcan := hC E (hE.mono (by omega)) m a hm w677183 hmn ha Ω M E.top w571670 w792515 w061939 w889180 w110366 V H w220291 w186306 w963278
    w334336 w337904
  refine ⟨w220291, w334336, hres, ?_⟩
  have h3 := w636426 w934531 k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.v153280 a q X) (E.v153280 a E.top w220291) ≤ dist (E.v153280 a q X) (E.v153280 a Ω w110366) + dist (E.v153280 a Ω w110366) (E.v153280 a E.top w220291) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end w920300.w541013.w714452

end
