module
public import P.M45971

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def w888436 (s : ℕ) {N N₁ : ℕ} (x : w778835 D N) (r : w778835 D (N₁ / s)) : w778835 D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def w839420 (s : ℕ) {N N₁ : ℕ} (x : w778835 D N) (r : w778835 D (N₁ / s)) : w778835 D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem w086648 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem w703549 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (w086648 hs₁)).ne'

private theorem w884482 {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : w778835 D N) (r : w778835 D (N₁ / s))
    (j : D) : (w888436 s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨w703549 hs₁⟩
  have hs0 : 0 < s := w086648 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem w049089 {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : w778835 D N} {r : w778835 D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (w839420 s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := w086648 hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold w839420
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem w898842 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : w778835 D N × w778835 D (N₁ / s) => (w888436 s p.1 p.2, w839420 s p.1 p.2) := by
  have hs0 : 0 < s := w086648 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [w884482 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [w884482 hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have w227885 : r = r' := funext hr
    subst w227885
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [w884482 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [w839420, sub_left_inj] at e2
      have hb : ∀ y : w778835 D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have w644468 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at w644468
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, w644468]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [w778835, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem w280825 {N : ℕ} [NeZero N] (N₁ : ℕ) :
    w932335.v780494 (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold w932335.v780494
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem w683847 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : w778835 D N) (r : w778835 D (N₁ / s)) (j : D) :
    (w888436 s x r j).val % s = (x j).val % s := by
  rw [w884482 hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem w045805 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : w131897 → w778835 D N} {R₁ : w131897 → w778835 D (N₁ / s)} (hL : w369767 L)
    (hR : w369767 R₁) (w646408 : Indep L R₁) :
    w369767 (v908891 (fun ω => w888436 s (L ω) (R₁ ω)) fun ω => w839420 s (L ω) (R₁ ω)) := by
  have hp : w369767 (v908891 L R₁) := w250976.mpr ⟨hL, hR, w646408⟩
  exact w063112.w523873 hp (Equiv.ofBijective _ (w898842 (D := D) hs hs₁))

theorem w345561 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : w131897 → w778835 D N} {R₁ : w131897 → w778835 D (N₁ / s)} (hL : w369767 L)
    (hR : w369767 R₁) (w646408 : Indep L R₁) {Θ : Type} {W : w131897 → Θ} (hW : Indep (v908891 L R₁) W) :
    w369767 (v908891 (fun ω => w888436 s (L ω) (R₁ ω)) fun ω => w839420 s (L ω) (R₁ ω)) ∧
      Indep (v908891 (fun ω => w888436 s (L ω) (R₁ ω)) fun ω => w839420 s (L ω) (R₁ ω)) W := by
  refine ⟨w045805 hs hs₁ hL hR w646408, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (w888436 s (L ω) (R₁ ω), w839420 s (L ω) (R₁ ω)) = (w888436 s (L ω') (R₁ ω'), w839420 s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem w526874 (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : w131897 → w778835 D N} {R₁ : w131897 → w778835 D (N₁ / s)}
    (hL : w369767 L) (hR : w369767 R₁) (w646408 : Indep L R₁) :
    v780494 (fun ω => w136914 b (L ω) ≠ w136914 b (w888436 s (L ω) (R₁ ω)) + (s : O) * w136914 b (w839420 s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, w136914 b (L ω) ≠ w136914 b (w888436 s (L ω) (R₁ ω)) + (s : O) * w136914 b (w839420 s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω w713276
    by_contra hcon
    push_neg at hcon
    refine w713276 ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [w136914, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [w884482 hs₁, w049089 hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (v724198.w344807 hsub).trans ?_
  have hU : w080701.v780494 (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, w080701.v780494 (fun ω => (L ω j).val < N₁) := by
    unfold w080701.v780494
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : w369767 (fun ω j => (fun j ω => L ω j) j ω) := hL
  have w721131 : ∀ j, w080701.v780494 (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [w063112.w134808 ((w834876.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact w280825 N₁
  calc ∑ j, w080701.v780494 (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => w721131 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end w883580.Field
