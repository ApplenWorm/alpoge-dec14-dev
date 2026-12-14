import P.M43902
import P.M62629
import P.M11882
import P.M55885

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

namespace w597945
variable {A : v166225} {n : ℕ} {S : v501792 A n} {P : A.w682678} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.v129527} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.v129527} {E : w648824 A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.v163401 P).M.F} {x : (A.v163401 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (w405995 : w369767 fun ω α => E α ω) (frame : w999350 P (w284285 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : v608917 P.1)))
  (hd : ∀ v, dist (y v) (S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤ e) (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2)
  (hx : dist x (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s))) ≤ 1)
include hP w405995 frame inj unit hd hu hx

theorem w504365 : dist x ((∑ v : Fin (K + 2), v467792 v) • S.v749107 (w284285 w s) (w685963 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N v467792 (P.2 s) w405995 frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold v467792; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← w162352] at exact
  have w994276 := (w603710 (A.v163401 P).mass P.1 (N := fun v => w910115 (N v : ZMod P.1)) (w353126.w001125.comp inj) u
    (fun v => v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E) (w356867 (P.2 s))).1
  have sum : ∑ v, dist (u v) (v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have w881442 := dist_triangle (u v) (v467792 v • y v) (v467792 v • S.v749107 (w284285 w (N v)) (w685963 j) P E)
      rw [w903466.v039638] at w881442
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (v467792 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (w994276.trans sum)) exact).trans_eq (by ring))

theorem w909724 (w755921 : w312431) {r ρ : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, w225675 (y v) = ρ)
    (hr : ∀ t, w225675 (S.v749107 (w284285 w t) (w685963 j) P E) = r ∧ (S.v749107 (w284285 w t) (w685963 j) P E).v463997 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ w225675 x.w219048 * r := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w482450 := (S.cont P hP).w482450 E _ (w685963 j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) w405995 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => w903596 j) inj unit
  simp only [← map_intCast P.2, ← w162352, w414012, Finset.univ_unique, Finset.sum_singleton] at w482450
  have w838100 : ∑ v, r * (r - dist (u v) (S.v749107 (w284285 w (N v)) (w685963 j) P E)) - S.κ ≤
      w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s))) (S.v749107 (w284285 w s) (w685963 j) P E) :=
    (hr 0).1 ▸ w482450
  have w351979 := w274152 w755921 w575353 he (fun v => (hr (N v)).1) hy hd hu
  have w305471 := w000746 (S.v749107 (w284285 w s) (w685963 j) P E)
    (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 (P.2 s))) x
  have cs := (abs_le.1 (w248048 x.w219048 (S.v749107 (w284285 w s) (w685963 j) P E).w219048)).2
  have c₂ := mul_le_mul_of_nonneg_left ((w560912.w257955 hm _).trans_eq (hr s).1) (w603083 x.w219048)
  rw [w560912.w401340 hm, (hr s).2, mul_zero, sub_zero, w044525] at cs
  rw [(hr s).1, dist_comm, w044525] at w305471
  linarith [mul_le_mul_of_nonneg_left hx w575353.le]
end w597945
open w597945

theorem w923898 : w900050 := by
  intro w072617 house point move w081356 w837740 w755921 finish A n L hN 𝒜 _ _ z z' w j u D c ok w938749 u0 hu lift Z w024166
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.v129527) = w284285 w 0 := by
    funext b l
    cases b <;> cases l <;> simp [w284285]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, w501155, hD⟩, rep⟩ := lift Z w024166
  obtain ⟨K, un⟩ : ∃ K, v502187 L K := ⟨_, v241572 hN⟩
  have M := w072617 L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have w441057 : (c : ℝ) ≤ L.U := by exact_mod_cast ok.w361913
  have w837908 := hN.w987722.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have w002935 : L.S.w889322 Z L.π := fun P hP => ((w081356 Z _ L.x w024166).1 L.S ok.w641148 P hP).imp fun E h => ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.w987722.1)⟩
  obtain ⟨N, w606045⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [w606045]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), w606045]
    omega
  have w727026 : ∀ v, ∃ g : w354531, w932892 (w060389 g Z) (v987712 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((w081356 Z _ L.x w024166).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h => le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.w987722.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [w938749 α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using w727026
  have w497879 : ∀ v : Fin (K + 2), ∃ y', A.v011500 L.ρ (v467792 v * A.D y) y' ∧ dist y' (v467792 v • y) ≤ 2 := fun v => by
    unfold v467792
    split_ifs
    · exact ⟨y, ⟨fin, w501155, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, w305471⟩ := A.w665973 fin w501155.w694196 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, w305471⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj w305471 using w497879
  obtain ⟨C⟩ := L.S.w727006.w482450.w701285 (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [w606045, w606045] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.v481252 _, w352097.w028290 (obj v).2.1 _⟩
  have w830506 : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.w316874 (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, w887932]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.v129527) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have w794695 : v896959.w168457 (u : A.v129527) ≤ L.J := by
    have := (house (0 : A.v129527) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right w441057 un.height.1
  have red := w837740 L.S C u _ (2 * L.J) ne un.range.2.1 (le_trans (add_le_add (w830506.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2) (by linarith [un.w456622.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁) (by rw [Nat.cast_succ c]; linarith [un.w456622.1]) fun _ _ h => h
  have w351979 : ∀ P ∈ L.S.W, L.S.w557519 P Z (w284285 w 0) (w685963 j) y (c * L.ε) (100 * L.π) → ∀ E,
      w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.w420401 P (g v • y)) (L.S.v749107 (w284285 w (N v)) (w685963 j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.w420401 P (g v • p v)) (v467792 v • A.w420401 P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ w024166.1 (off v) (w780854 w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← v166225.w817772, show (v467792 v • g v • y : A.M.F) = g v • v467792 v • y from (A.tow058570.w527087 _ _ _).symm]
      refine ((v166225.w586893 P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact w305471 v⟩
  have frames : ∀ P ∈ L.S.W, w999350 P (w284285 w 0) → ∀ t, w999350 P (w284285 w t) := fun P hP f t => by
    obtain ⟨E, hE⟩ := w002935 P hP
    have := ((point L.S P _ E hP f hE.1).w381272 (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show w025540 (fun _ : Unit => false) (fun _ => true) (fun _ => t) (w284285 w 0) = w284285 w t by
      funext b l; cases b <;> cases l <;> simp [w284285, w025540]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), v467792 v := ⟨_, rfl⟩
  have w568829 : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, w887932]
  have w286316 : ∀ P ∈ L.S.W, L.S.w557519 P Z (w284285 w 0) (w685963 j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : v608917 P.1))) ∧ dist (A.w420401 P (C.v892529 u))
        (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => A.w420401 P (g v • p v)) (w356867 (P.2 u))) ≤ 1 → ∀ E, w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.w420401 P (C.v892529 u)) (k • L.S.v749107 (w284285 w u) (w685963 j) P E) ≤ k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := w504365 (x := A.w420401 P (C.v892529 u)) (s := (u : A.v129527)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (w351979 P hP h.1 E hE).1 (w351979 P hP h.1 E hE).2 h.2.2.2
      rw [w568829, hk]
      linarith [un.w286316.2.2]
  have height : A.D (C.v892529 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.w701285 good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.w456622.2.2.2) un.w456622.2.2.1)
    obtain ⟨E, w636585⟩ := w002935 P hP
    have hE : w395727 ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨w636585.1, w636585.2.trans (by linarith)⟩
    have hx := hx.trans un.w286316.2.1
    have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.w286316.1.le
    have w483221 := w529149 j L.S
    obtain ⟨w146188, lo, small, G₁, G₂⟩ := un.w464261 (w113447 L.S (w685963 j) 0) _ (Real.sqrt_nonneg _) e0 (mul_le_mul_of_nonneg_right w441057 un.w286316.1.le)
      w483221.1 (w483221.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.w963999)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (w685963 j) (w685963 j)).2
    have w043798 : ∀ (a : w354531) (x : A.M.F), w225675 (a • x) = w225675 x := fun a x =>
      (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 (by rw [← w206583, ← w206583]; exact A.tow058570.w808764 a x x)
    have w575353 := (half_pos w146188).trans_le lo
    have low := w909724 hP hE.1 h.1 inj unit (w351979 P hP h E hE).1 (w351979 P hP h E hE).2 hx w755921 w575353 small
      (fun v => (v166225.w466093 P _).trans (w043798 _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have w118672 : w225675 (A.w420401 P (C.v892529 u)).w219048 = w225675 (C.v892529 u).w219048 := by
      rw [w560912.w219048, v166225.w194888, ← v166225.w997375, v166225.w466093, w560912.w219048]
    have up : w225675 (C.v892529 u).w219048 ≤ k * (w113447 L.S (w685963 j) 0 + (c * L.ε + L.ε / 2)) := by
      have w881442 : w225675 (A.w420401 P (C.v892529 u)) ≤ _ + w903466.w225675 (k • L.S.v749107 (w284285 w u) (w685963 j) P E) :=
        dist_triangle (A.w420401 P (C.v892529 u)) (k • L.S.v749107 (w284285 w u) (w685963 j) P E) 0
      rw [v166225.w466093, w889675, (hr u).1] at w881442
      linarith [w560912.w257955 hm (C.v892529 u), w286316 P hP ⟨h, inj, unit, hx⟩ E hE]
    have w007073 : ∑ v, w225675 (g v • p v).w219048 ≤ (2 + K / 2) * w225675 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * w225675 y + 2) fun v _ => ?_).trans_eq ?_
      · have w881442 : w225675 (p v) ≤ _ + w903466.w225675 (v467792 v • y) := dist_triangle (p v) (v467792 v • y) 0
        rw [w889675] at w881442
        linarith [w560912.w257955 hm (g v • p v), w043798 (g v) (p v), w305471 v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
        simp
        ring
    rw [w118672] at low
    have w450000 := L.S.w963999
    have w464261 := w965740 (S := ∑ v, w225675 (g v • p v).w219048) (w603083 _) k.coe_nonneg (by linarith [un.w286316.1]) w146188 lo up
      (by linarith [mul_le_mul_of_nonneg_right w007073 w575353.le]) (by positivity) G₁ G₂
    have law := L.S.w727006.w482450.w464261 C u u0 neg
    have := mul_le_mul_of_nonneg_left w464261 (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [w568829] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', w177215⟩ := finish L hN Z Z id (w284285 w u) (w284285 w u) (w685963 j) (C.v892529 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, w568829]; positivity) (L.S.w727006.w482450.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [v501792.v749107, (L.S.cont P hP).w515110.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact w286316 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.w286316.2.1⟩ E hE⟩) w002935 w024166.1
    (le_trans (show v780494 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [w080701.v780494]) w837908.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at w177215

end w439130.w906888.w682013
