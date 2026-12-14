module

public import P.M91504
public import P.M36663


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w689258
open w357961.w080701.w063112

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def w613111 (a q : ℕ) {b : ℕ} (e : w778835 D a) (h : w778835 D b) : w778835 D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def w297822 (q : ℕ) {s : ℕ} (w : w778835 D s) : w778835 D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem w448749 {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem w806929 {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : w778835 D a) (h : w778835 D b) (k : D) :
    (w613111 (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold w613111
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact w448749 (ZMod.val_lt _) (ZMod.val_lt _)

theorem w726118 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : w778835 D a × w778835 D b => w613111 (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ w214820
  have w573381 : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← w806929 hab, ← w806929 hab]
    exact congrArg (fun f => (f k).val) w214820
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (w573381 k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (w573381 k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def w171298 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : w778835 D a × w778835 D b ≃ w778835 D q :=
  Equiv.ofBijective (fun p => w613111 a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨w726118 hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem w060874 (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : w778835 D a) (h : w778835 D b) : w883580.Field.w136914 bs (w613111 a q e h) = w883580.Field.w136914 bs e + (a : O) * w883580.Field.w136914 bs h := by
  simp only [w883580.Field.w136914, w806929 hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def w103432 (haq : a ∣ q) (w994966 : a ∣ s) (d : w778835 D q) (w : w778835 D s) : w778835 D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom w994966 (ZMod a) (w k)

theorem w736937 {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def v414535 (haq : a ∣ q) (w994966 : a ∣ s) :
    (w778835 D q × w778835 D s × w778835 D b × w778835 D b) →+ (w778835 D a × w778835 D b × w778835 D b × (Unit → w778835 D q)) :=
  AddMonoidHom.mk' (fun x => (w103432 haq w994966 x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [w103432, map_add] <;> abel)

theorem w827262 (haq : a ∣ q) (w994966 : a ∣ s) : Function.Surjective (v414535 (D := D) (b := b) haq w994966) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective w994966 (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (w103432 haq w994966 (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [w103432]
  rw [Classical.choose_spec (ZMod.castHom_surjective w994966 (e k - ZMod.castHom haq _ (d () k)))]
  abel

def v725549 (haq : a ∣ q) (w994966 : a ∣ s) (π : w778835 D b × w778835 D b →+ w778835 D b) :
    (w778835 D q × w778835 D s × w778835 D b × w778835 D b) →+ (w778835 D s × w778835 D a × w778835 D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, w103432 haq w994966 x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [w103432, map_add] <;> abel)

theorem w305877 (haq : a ∣ q) (w994966 : a ∣ s) (π : w778835 D b × w778835 D b →+ w778835 D b)
    (hπ : Function.Surjective π) : Function.Surjective (v725549 (D := D) haq w994966 π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom w994966 _ (w k))), w, hh), ?_⟩
  show (w, w103432 haq w994966 _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [w103432]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom w994966 _ (w k)))]
  abel

def w207706 : (w778835 D q × w778835 D s × w778835 D b × w778835 D b) →+ (w778835 D s × w778835 D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem w269378 : Function.Surjective (w207706 (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def w766643 (haq : a ∣ q) (w994966 : a ∣ s) (U : w131897 → w778835 D q × w778835 D s × w778835 D b × w778835 D b) : w131897 → w778835 D a :=
  fun ω => w103432 haq w994966 (U ω).1 (U ω).2.1

def w309507 (haq : a ∣ q) (w994966 : a ∣ s) (π : w778835 D b × w778835 D b →+ w778835 D b)
    (U : w131897 → w778835 D q × w778835 D s × w778835 D b × w778835 D b) : w131897 → w778835 D q :=
  fun ω => w613111 a q (w766643 haq w994966 U ω) (π (U ω).2.2)

def w903079 (haq : a ∣ q) (w994966 : a ∣ s) (π : w778835 D b × w778835 D b →+ w778835 D b)
    (U : w131897 → w778835 D q × w778835 D s × w778835 D b × w778835 D b) : w131897 → w778835 D q :=
  fun ω => w309507 haq w994966 π U ω - w297822 q (U ω).2.1

theorem v248312 (bs : Module.Basis D ℤ O) (haq : a ∣ q) (w994966 : a ∣ s) (hab : a * b = q)
    {U : w131897 → w778835 D q × w778835 D s × w778835 D b × w778835 D b} (hU : w369767 U)
    (π : w778835 D b × w778835 D b →+ w778835 D b) (hπ : Function.Surjective π) :
    w369767 (v908891 (fun ω => (U ω).2.1) (w309507 haq w994966 π U)) ∧
    w369767 (v908891 (fun ω => (U ω).2.1) (w903079 haq w994966 π U)) ∧
    (∀ ω, w883580.Field.w136914 bs (w309507 haq w994966 π U ω) = w883580.Field.w136914 bs (w766643 haq w994966 U ω) + (a : O) * w883580.Field.w136914 bs (π (U ω).2.2)) ∧
    (∀ ω, w909024 bs a (w883580.Field.w136914 bs (U ω).1) = w909024 bs a (w883580.Field.w136914 bs (w903079 haq w994966 π U ω))) ∧
    v780494 (fun ω => w883580.Field.w136914 bs (w309507 haq w994966 π U ω) ≠ w883580.Field.w136914 bs (U ω).2.1 + 1 * w883580.Field.w136914 bs (w903079 haq w994966 π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : w369767 (fun ω => ((U ω).2.1, w766643 haq w994966 U ω, π (U ω).2.2)) :=
    w369767.comp hU (w904530 (v725549 haq w994966 π) (w305877 haq w994966 π hπ))
  have hi : w369767 (v908891 (fun ω => (U ω).2.1) (w309507 haq w994966 π U)) :=
    w523873 h0 ((Equiv.refl _).prodCongr (w171298 hab))
  have hii : w369767 (v908891 (fun ω => (U ω).2.1) (w903079 haq w994966 π U)) :=
    w523873 hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (w297822 q w))
  refine ⟨hi, hii, fun ω => w060874 bs hab _ _, fun ω => ?_, ?_⟩
  · rw [w147857, w147857]
    funext k
    rw [← w736937 haq, ← w736937 haq]
    have e1 : ZMod.castHom haq (ZMod a) (w903079 haq w994966 π U ω k) =
        ZMod.castHom haq (ZMod a) (w309507 haq w994966 π U ω k) - ZMod.castHom w994966 (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (w309507 haq w994966 π U ω k - w297822 q (U ω).2.1 k) = _
      rw [map_sub, w736937 w994966]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (w309507 haq w994966 π U ω k) = w766643 haq w994966 U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((w766643 haq w994966 U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [w766643, w103432]
    abel
  · obtain ⟨-, w575570, hind⟩ := w250976.1 hii
    have key := w883580.Field.w155340 bs w575570 (t := fun ω => w883580.Field.w136914 bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (w883580.Field.w136914 bs) h))
      (B := s) (fun ω => w090722 bs _)
    refine le_trans (le_of_eq ?_) key
    refine w262259 fun ω => ?_
    have w800729 : w251105 bs (w903079 haq w994966 π U ω) (w883580.Field.w136914 bs (U ω).2.1) = w309507 haq w994966 π U ω := by
      funext k
      simp only [w251105, w147857, Pi.add_apply, w903079, Pi.sub_apply, w297822, sub_add_cancel]
    rw [w800729, one_mul, add_comm (w883580.Field.w136914 bs (U ω).2.1)]

end w689258

open w357961.w080701.w063112 in
theorem v761929 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.v886155 m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : w131897 → w778835 E.w.D E.top) (W : w131897 → w778835 E.w.D (E.w430760 E.υ))
        (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H₁ H₂ : w131897 → w778835 E.w.D (E.w430760 r)),
        w369767 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ w369767 A₁ ∧ w369767 A₂ ∧
        v780494 (fun ω => E.w.w623945 1 A₁ ω ≠ E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        v780494 (fun ω => E.w.w623945 1 A₂ ω ≠ E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        w369767 D ∧ w369767 (v908891 W D) ∧ w369767 (v908891 W D₁) ∧ w369767 (v908891 W D₂) ∧
        v780494 (fun ω => E.v163401 r D ω ≠ E.v163401 r D₁ ω) ≤ E.sc.τ / 8 ∧
        v780494 (fun ω => E.v163401 r D ω ≠ E.v163401 r D₂ ω) ≤ E.sc.τ / 8 ∧
        v780494 (fun ω => E.w.w623945 1 A₁ ω ≠ E.w.w623945 1 W ω + 1 * E.w.w623945 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        v780494 (fun ω => E.w.w623945 1 A₂ ω ≠ E.w.w623945 1 W ω + 1 * E.w.w623945 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.w982104
  have w354342 : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [w541013.Υ, w541013.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have w994966 : E.P ^ r ∣ E.w430760 E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.w430760 r = E.top := by
    simp only [w541013.w430760, w541013.top]
    rw [← pow_add]
    congr 1
    omega
  have w348298 : E.w430760 E.υ * E.Υ = E.top := by
    simp only [w541013.w430760, w541013.top, w541013.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := w357961.w080701.w945056
    (w778835 E.w.D E.top × w778835 E.w.D (E.w430760 E.υ) × w778835 E.w.D (E.w430760 r) × w778835 E.w.D (E.w430760 r)) ∅
  obtain ⟨hA1, hD1, w470047, w855972, hw1⟩ :=
    w689258.v248312 (E.w.v072991 1) haq w994966 hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, w750152, w030923, w460915, w503105⟩ :=
    w689258.v248312 (E.w.v072991 1) haq w994966 hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have w285079 : w369767 (v908891 (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    w369767.comp hU (w904530 w689258.w207706 w689258.w269378)
  have hτ := E.sc.w282656
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, w651980, -⟩, -⟩ := E.w654594
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w879478 : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ w857782 hE.1) w874779
  have w320978 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ w320978 hE.1) w651980
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have w958299 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have w607208 : 1 ≤ E.sc.τ * E.g.β := by
    have w814361 : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right w665466 w814361.le
    rwa [inv_mul_cancel₀ w814361.ne'] at this
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simpa [w541013.Υ] using this
  have w376869 : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have w858854 : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.w430760 E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.w430760 E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.w430760 E.υ : ℕ) * (E.Υ : ℕ) := by rw [← w348298]; push_cast; ring
    have w190203 : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ w190203, hq]
    nlinarith [mul_le_mul_of_nonneg_left w376869 hs0.le]
  refine ⟨fun ω => (U ω).1, w689258.w903079 haq w994966 (AddMonoidHom.fst _ _) U,
    w689258.w903079 haq w994966 (AddMonoidHom.snd _ _) U, w689258.w309507 haq w994966 (AddMonoidHom.fst _ _) U,
    w689258.w309507 haq w994966 (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, w689258.w766643 haq w994966 U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    w369767.comp hU (w904530 (w689258.v414535 haq w994966) (w689258.w827262 haq w994966)),
    w949131 hA1, w949131 hA2, ?_, ?_, w949131 w285079, w285079, hD1, w750152, ?_, ?_,
    hw1.trans hbound, w503105.trans hbound⟩
  · rw [w030168 fun ω h => h (w470047 ω)]; positivity
  · rw [w030168 fun ω h => h (w030923 ω)]; positivity
  · rw [w030168 fun ω h => h (w855972 ω)]; positivity
  · rw [w030168 fun ω h => h (w460915 ω)]; positivity

end w920300.w541013.w964170

end
