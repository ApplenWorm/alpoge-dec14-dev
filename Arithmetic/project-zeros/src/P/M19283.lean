module

public import P.M58192
public import P.M17638
public import P.M24918
public import P.M75763

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w544518

namespace w193356

theorem w804251 (E : w541013 L) {κ : ℕ} (w034648 : E.v364617 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.w229224 := w034648.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := w034648.2.1
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hW := E.w654594.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have w813904 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ w857782
  have w384177 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ w813904 (by omega : 2 ≤ E.w229224)).trans hW.2.2.2.1
  have w787792 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w288152 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) w384177 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans w787792
  have w607208 : E.g.β⁻¹ ≤ E.sc.τ := E.w654594.1.1.2
  have w814361 : 0 < E.g.β := by linarith
  have w280692 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) w288152
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.w982104) _
    exact_mod_cast (h1.le.trans h2)
  have w973356 : E.Z ≤ E.sc.T :=
    (le_self_pow₀ w081952 (by omega : κ + 2 ≠ 0)).trans hZT
  have w958299 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans w973356
  have w180398 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ w081952 (by omega : κ ≤ κ + 2)).trans hZT
  have w795835 : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.w487912]
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have w204879 : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul w958299 w180398 w204879 (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul w607208 w288152 (by positivity) (le_trans (by positivity) w607208)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have w560602 : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have w531508 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) w560602
    have w142267 : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have w823203 := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have w748634 : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have w874698 : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [w748634, w874698]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ w280692 (by norm_num)]
  nlinarith

theorem w569290 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (w358845 : ∀ i j, G i j = 0 ∨ G i j = 1) {w388578 : ι → ℕ} [∀ i, NeZero (w388578 i)]
    (Y : ι → w131897 → w778835 E.w.D E.top) (X' : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (i : ι) (ω : w131897)
    (h : ∀ c, (Y i ω c).val + ∑ l, w388578 l < E.top) :
    E.w.w623945 1 (w621177.w453209 E G Y X' i) ω =
      1 * E.w.w623945 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * w136914 (E.w.v072991 1) (X' l ω) := by
  have w107972 : ∀ c, ((w621177.w453209 E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, w388578 l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases w358845 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : w621177.w453209 E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold w621177.w453209
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases w358845 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases w358845 i l with hg | hg <;> simp [hg]
  simp only [w883580.Field.v690086.w178017.w623945, w883580.Field.w136914, w107972, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end w193356

theorem w348164 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)]
      [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
      (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ w388578 i) → (∀ i, E.P ^ r ∣ w989692 i) → (∀ i, w989692 i * E.Υ ≤ w388578 i) → (∀ i, w388578 i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, v780494 (fun o => E.w.w623945 1 (w621177.w453209 E G (w621177.w073079 E G r D H)
          (fun l => w621177.w042137 (X l) (D l)) i) o ≠
          1 * E.w.w623945 1 (w621177.w073079 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * w136914 (E.w.v072991 1) (w621177.w042137 (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G w388578 w989692 _ _ X D H hcard hr w358845 w557112 w769764 w883164 w224355 hqX hU i
  classical
  have w080981 := w193356.w804251 E hE
  have w844436 := w401491.w733309 E r G w388578 w989692 X D H hr w557112 w883164 hU
  have hL : w369767 (fun ω i => w621177.w073079 E G r D H i ω) := (w250976.1 w844436).1
  have w467514 : w369767 (w621177.w073079 E G r D H i) :=
    ((w834876 (E := fun i ω => w621177.w073079 E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, w369767 (fun ω => w621177.w073079 E G r D H i ω c) := fun c =>
    ((w834876 (E := fun c ω => w621177.w073079 E G r D H i ω c)).1 w467514).1 c
  set K : ℕ := ∑ l, w388578 l with w894063
  have w059894 : ∀ ω, (E.w.w623945 1 (w621177.w453209 E G (w621177.w073079 E G r D H)
      (fun l => w621177.w042137 (X l) (D l)) i) ω ≠
        1 * E.w.w623945 1 (w621177.w073079 E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * w136914 (E.w.v072991 1) (w621177.w042137 (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (w621177.w073079 E G r D H i ω c).val := by
    intro ω w713276
    by_contra hno
    push_neg at hno
    apply w713276
    refine w193356.w569290 E G w358845 (w621177.w073079 E G r D H) (fun l => w621177.w042137 (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have w280692 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have w387574 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (w388578 l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (w388578 l : ℝ) * E.Υ := by rw [w894063]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop w280692]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ v780494 (fun ω => ∃ c : E.w.D, E.top - K ≤ (w621177.w073079 E G r D H i ω c).val) :=
        v724198.w344807 w059894
    _ ≤ ∑ c : E.w.D, v780494 (fun ω => E.top - K ≤ (w621177.w073079 E G r D H i ω c).val) :=
        w920300.v493898.w755990.w370327 _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (w883580.w961856.w386162 (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left w387574 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := w080981

end w544518

end w920300.w541013

end
