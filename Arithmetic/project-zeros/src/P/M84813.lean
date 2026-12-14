module

public import P.M80458
public import P.M68555
public import P.M42479
public import P.M72875
public import P.M74183
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w605544
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w007417 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]

theorem w824956 (E : w541013 L) {q q' : ℕ} (X : w131897 → w778835 E.w.D q) (X' : w131897 → w778835 E.w.D q') (o : w131897)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.w623945 1 X o = E.w.w623945 1 X' o := by
  simp only [v690086.w178017.w623945, w883580.Field.w136914, h]

theorem w957487 (E : w541013 L) (r : ℕ) {q q' : ℕ} (X : w131897 → w778835 E.w.D q) (X' : w131897 → w778835 E.w.D q')
    (o : w131897) (h : ∀ j, (X o j).val = (X' o j).val) : E.v163401 r X o = E.v163401 r X' o := by
  funext j
  rw [w007417, w007417, h]

theorem w162601 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : w131897 → w778835 E.w.D N) (H : w131897 → w778835 E.w.D K) (h : w369767 (v908891 Y H)) :
    w369767 (v908891 (E.v163401 r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let w988487 : w778835 E.w.D N →+ w778835 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have w003901 : Function.Surjective w988487 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : w778835 E.w.D N × w778835 E.w.D K →+ w778835 E.w.D (E.P ^ r) × w778835 E.w.D K :=
    w988487.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := w003901 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := w369767.comp h (w904530 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.v163401 r Y o j = ZMod.cast (Y o j)
  rw [w007417, ZMod.cast_eq_val, Int.cast_natCast]

theorem w510005 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.w430760 r = E.top := by
  simp only [w541013.w430760, w541013.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem w464910 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : w131897 → w778835 E.w.D N) (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (v908891 Y H)) :
    w369767 (E.w302592 r Y H E.top) := by
  have hp := w162601 E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.w430760 r = N' →
      w369767 (fun o (j : E.w.D) => ((((E.v163401 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (v476373.w815037 (E.v163401 r Y) H hp).1
  exact key E.top (w510005 E hr)

theorem w036189 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : w131897 → w778835 E.w.D N) (H : w131897 → w778835 E.w.D (E.w430760 r)) (o : w131897) :
    E.v163401 r (E.w302592 r Y H E.top) o = E.v163401 r Y o := by
  funext j
  have htop := w510005 E hr
  have hlt : (E.v163401 r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.v163401 r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.v163401 r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.w430760 r := Nat.mul_le_mul_left _ h2
  rw [w007417]
  simp only [w541013.w302592]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def v769418 (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem w349668 {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (v769418 Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem w069175 {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (v769418 Ω M) := by
  intro x y h
  have w573381 := congrArg ZMod.val h
  rw [w349668, w349668] at w573381
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) w573381
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have w976298 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at w573381
    exact Nat.eq_of_mul_eq_mul_left w976298 (Nat.add_left_cancel w573381)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def w857616 (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    w778835 D Ω × w778835 D M ≃ w778835 D (Ω * M) :=
  Equiv.ofBijective (fun x j => v769418 Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => w069175 (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem w381340 (E : w541013 L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : w131897 → w778835 E.w.D Ω) (V : w131897 → w778835 E.w.D M) (o : w131897) :
    E.v163401 r (w173761.lift X V) o = E.v163401 r X o := by
  funext j
  have w573381 : (w173761.lift X V o j).val = (X o j).val + Ω * (V o j).val := w349668 (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [w007417, w007417, w573381, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem w704526 (E : w541013 L) (hE : E.v364617 7) {m N : ℕ} (w595136 : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : w668408 E.w E.sc m N := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  refine ⟨hY, ?_⟩
  have w513159 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.w982104 : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) w513159
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [w541013.top, Nat.cast_pow, Real.log_pow]
  have w587115 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast w595136) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.w472339]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ w081952 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left w587115 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans w985095) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem w276402 (E : w541013 L) {j : ℕ} (hj : j + 2 ≤ E.w229224) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have he1 : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
  have w735590 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem w636426 {Z : ℝ} (w512847 : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w019127]; exact w512847
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end w920300.w541013.w605544

end
