module

public import P.M20465
public import P.M69489
public import P.M17198
public import P.M10674
public import P.M74183
public import P.M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w225382
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w668444

variable {E : w541013 L}

theorem w342624 (x y : E.w.W.M.F) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  have h := w933315 x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem w013300 (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, w225675 x ≤ M) →
    w225675 (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := w013300 M l (fun y hy => h y (by simp [hy]))
    have h3 := w342624 (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem w954858 {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, w225675 (u i) ≤ M) :
    w225675 (w381257 s u) ≤ s.card * M := by
  have h1 := w013300 (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem w352320 (F : E.w168529) : w369767 (F.X.X 0) := by
  have h := F.X.w536483 0 (Nat.zero_le _)
  have h1 := w369767.v206528 (w369767.snd h)
  exact (w834876.1 h1).1 ⟨0, by omega⟩

theorem w830413 (F : E.w168529) : w369767 fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j) := by
  have h := F.X.w536483 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → w778835 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → w778835 E.w.D F.S.w245590) ≃
      ((j : Fin F.S.r) → w778835 E.w.D (F.S.N j) × w778835 E.w.D F.S.w245590) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → w778835 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - v349236.w785909.w249855 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + v349236.w785909.w249855 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : w369767 (v908891 (fun ω (j : Fin F.S.r) => (w873665 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    w063112.w523873 h e
  exact w369767.v206528 h2

theorem w619924 (E : w541013 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (w778835 E.w.D q)) ≤ E.Z ^ 8 := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (w778835 E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [w778835, Fintype.card_pi, ZMod.card]
  have w460004 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.w982104
  have w011886 : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have w742694 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ w081952
    linarith
  have w546679 : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [w541013.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← w546679]; exact Real.log_le_log w190203 hqt
  rw [hcard, Real.log_pow]
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq w579870
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (w742694.trans w985095) (mul_nonneg w579870 w011886) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem w612433 (E : w541013 L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : w131897 → w778835 E.w.D q)
    (hV : w369767 V) : w225675 (w851296 E.w.W V) ≤ E.Z ^ 4 := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have h := w541013.w881223 E V hV
  have h2 : w225675 (w851296 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact w619924 E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem w265438 (E : w541013 L) (F : E.w168529) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, w131897 → w778835 E.w.D (q j)) (hV : ∀ j, w369767 (V j)) :
    w225675 (E.A⁻¹ • w381257 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • w851296 E.w.W (V j)) ≤ E.Z ^ 5 := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w814361 : 0 < E.g.β := E.g.w751549
  have w671926 : E.A ≠ 0 := by
    unfold w541013.A; exact (Real.toNNReal_pos.2 (mul_pos w814361 w019127)).ne'
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.w713121
  rw [w883580.w024786]
  have w220495 : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      w225675 (E.A⁻¹ • ((F.σ j).toNNReal • w851296 E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold w541013.A; exact Real.toNNReal_le_toNNReal (F.w364546 j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ w671926).le
    have w860464 : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, w903466.w889675]
    have hF := w612433 E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * w225675 (w851296 E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul w860464 hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := w954858 Finset.univ _ (E.Z ^ 4) w220495
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end w668444

open w668444 in
theorem w847700 : ∃ κ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    w225675 F.B ≤ E.Z ^ κ ∧
      w225675 (E.w158919 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.w245590) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • w262893.w536291 F) ≤ E.Z ^ κ ∧
      w225675 (E.A⁻¹ • w262893.w311291 F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := w541013.w776504 (L := L)
  obtain ⟨c₃, h₃⟩ := w541013.w696611 (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w449104 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.w713121
  have w600352 := w830413 F
  have w969483 : ∀ i : Fin F.S.r, w369767 fun ω => (w873665 F i ω, F.X.U ω i) := fun i => (w834876.1 w600352).1 i
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w365757 : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ w747623).trans h
    · exact h.le
  have w312501 : F.S.w245590 ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ w747623).trans F.w185369).trans (w365757 F.r le_rfl)
  have w461379 : E.Z ≤ E.Z ^ 10 := le_self_pow₀ w081952 (by norm_num)
  have w736493 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ w081952 (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.w740982 F.v) (F.X.X 0) F.w988617 (w352320 F)
  have hnB : w225675 F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg w019127.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.w245590)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact w449104)
    (fun j => ⟨F.w562341.trans F.w206267, F.w881334, F.w713121, w346616.w205903.w608962 F j, F.w243707⟩)
    (fun j => w369767.snd (w969483 j))
  have w486499 : w225675 (E.A⁻¹ • w262893.w536291 F) ≤ E.Z ^ 5 :=
    w265438 E F (fun j => F.S.N j)
      (fun j => w365757 j (by have := j.isLt; have := F.r_eq; omega)) (w873665 F) (fun j => w369767.v206528 (w969483 j))
  have w619907 : w225675 (E.A⁻¹ • w262893.w311291 F) ≤ E.Z ^ 5 :=
    w265438 E F (fun _ => F.S.w245590) (fun _ => w312501) (fun j ω => F.X.U ω j)
      (fun j => w369767.snd (w969483 j))
  refine ⟨hnB.trans w461379, ?_, w619907.trans w736493⟩
  have h := w342624 (E := E) (E.w158919 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.w245590) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • w262893.w536291 F)
  have w429335 : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ w081952 (by norm_num : (5 : ℕ) ≠ 0)]
  have w911673 : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end w920300.w541013.w262893.w225382

end
