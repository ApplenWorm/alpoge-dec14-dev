module
public import P.M91504
public import P.M61650
public import P.M37888
public import P.M84813
public import P.M24918
public import P.M41619

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w200861.w837589
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w435309 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem w470521 (E : w541013 L) (r : ℕ) {q : ℕ} (Y : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.v072991 1).repr (w136914 (E.w.v072991 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [w577046]
  exact Int.cast_natCast _

theorem w880173 (k : ℕ) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have w857782 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.w487912]
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have w650637 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ w081952 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w236722 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 hcR
  have w735590 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) w236722)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) w650637 k)

theorem w623712 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    w369767 (v908891 (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) (E.w947723 X Y)) := by
  have w449987 : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' w795422]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ w795422
  have w956047 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom w956047 (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let w988487 : w778835 E.w.D (E.P ^ e) →+ w778835 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have w003901 : Function.Surjective w988487 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let w085608 : ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have w029106 : Function.Surjective w085608 := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [w085608]⟩
  have h0 := w369767.comp hU (w904530 w085608 w029106)
  let ψ : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := w369767.comp h0 (w546029 (Equiv.ofBijective ψ hψ))
  let f2 : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (w988487.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := w003901 y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := w369767.comp h1 (w904530 f2 hf2)
  let φ : w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      w778835 E.w.D (E.P ^ e * E.Υ ^ 4) × w778835 E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        w435309 hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := w369767.comp h2 (w546029 (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.v163401 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [w470521, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg w956047, ZMod.cast_eq_val]
  ring

theorem w655749 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    w369767 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ w795422) _
  let f : ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := w369767.comp hU (w904530 f hf)
  have w286148 : w369767 (v908891 (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := w605544.w162601 E r hdvd _ H' w286148
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      w369767 (fun o (j : E.w.D) => ((((E.v163401 r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (v476373.w815037 (E.v163401 r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' w795422])

theorem w919029 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (e : ℕ) (W : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)), w369767 W →
    v780494 (fun o => E.w.w623945 1 W o ≠ E.w.w623945 1 (E.w947723 W U) o + (-1) * E.w.w623945 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w747623 (by norm_num))
  have w943554 : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.w623945 1 W o ≠ E.w.w623945 1 (E.w947723 W U) o + (-1) * E.w.w623945 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have w573381 : ∀ j, (E.w947723 W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [w541013.w947723]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [v690086.w178017.w623945, w883580.Field.w136914, w573381, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (w883580.w961856.w283086 himp).trans ?_
  refine (w883580.Field.w743368.w521121 _ _).trans ?_
  have hj : ∀ j, v780494 (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have w253854 : w369767 (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := w369767.comp hW (w904530 _ hs)
      convert this using 1
      funext o
      rfl
    have := w883580.w961856.w386162 w253854 (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.w654594.1
  obtain ⟨-, -, w874779, w691213, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.w487912
  have hc1 : 1 ≤ E.w229224 := le_trans (by norm_num) hcR
  have w108647 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) w874779
  have w055743 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) w691213
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.w512968
    simp only [w541013.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.w982104
    have w462571 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have w512847 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have w529203 : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have w853981 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast w747623
  have w502249 : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [w943554]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [w502249]
  have w313343 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have w594193 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have w843468 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ w055743.le
    rwa [inv_mul_cancel₀ w055743.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) w594193
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left w843468 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end w920300.w541013.w200861.w837589

end
