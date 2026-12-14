module

public import P.M80458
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
namespace w920300.w541013.w714452
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945, w577046]

theorem w162601 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (v908891 Y H)) :
    w369767 (v908891 (E.v163401 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let w988487 : w778835 E.w.D E.top →+ w778835 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have w003901 : Function.Surjective w988487 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : w778835 E.w.D E.top × w778835 E.w.D (E.w430760 r) →+ w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.w430760 r) :=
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
  rw [w662881, ZMod.cast_eq_val, Int.cast_natCast]

theorem w932677 (E : w541013 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (v908891 Y H)) :
    w369767 (E.w815037 r Y H) := by
  have hp := w162601 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.w430760 r = N →
      w369767 (fun o (j : E.w.D) => ((((E.v163401 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (v476373.w815037 (E.v163401 r Y) H hp).1
  exact key E.top (by simp only [w541013.w430760, w541013.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem w709526 (E : w541013 L) (hE : E.v364617 7) {m r : ℕ} (hs : E.v886155 m r E.top) : w668408 E.w E.sc m E.top := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hW := E.w654594.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ w857782) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ w857782)) hW.2.2.2.1
  have w460004 : 5 ≤ E.P := E.w982104
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have w053036 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [w541013.Υ, Nat.cast_pow]; exact E.w512968
  have w747623 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have w983297 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ w747623 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left w983297 hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have w513159 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) w513159
    have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [w541013.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ w081952 (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.w472339]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans w985095) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem w499761 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.v886155 m r E.top → ∀ δ : ℝ, E.w267190 m r δ a → ∀ (Y Y' : w131897 → w778835 E.w.D E.top), w369767 Y → w369767 Y' →
        v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r Y' o) ≤ E.sc.τ / 4 →
        dist (E.v153280 a E.top Y) (E.v153280 a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm w677183 hmn ha hr hs δ hT Y Y' hY hY' hres
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have w578864 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
    exact_mod_cast hr.trans (w329684.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := v476373.w161858 (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (w778835 E.w.D (E.w430760 r))
  have w990265 : ∀ i : Fin 2, w704569 (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have w821971 : w369767 (v908891 Y H) := w181844.w291054 hY hH (Indep.mono hind (w990265 0) (w181844.w656511 H))
  have w145017 : w369767 (v908891 Y' H) :=
    w181844.w291054 hY' hH (Indep.mono hind (w990265 1) (w181844.w656511 H))
  have h1 := hT hs Y H w821971
  have h2 := hT hs Y' H w145017
  have hU := w932677 E r w578864 Y H w821971
  have hU' := w932677 E r w578864 Y' H w145017
  have hsub : v780494 (fun o => E.w.w623945 1 (E.w815037 r Y H) o ≠ E.w.w623945 1 (E.w815037 r Y' H) o) ≤
      v780494 (fun o => E.v163401 r Y o ≠ E.v163401 r Y' o) :=
    w181844.w344807 (fun o w713276 heq => w713276 (by
      have hx : E.w815037 r Y H o = E.w815037 r Y' H o := by
        funext j
        show ((((E.v163401 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.v163401 r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show w136914 (E.w.v072991 1) (E.w815037 r Y H o) = w136914 (E.w.v072991 1) (E.w815037 r Y' H o)
      rw [hx]))
  have w763468 : v780494 (fun o => E.w.w623945 1 (E.w815037 r Y H) o ≠ E.w.w623945 1 (E.w815037 r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.w282656]
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm, hmn, E.g, E.w654594, E.w989337, ha⟩
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have hadm := w709526 E (hE.mono (by omega)) hs
  have w752278 := E.ℛ.w561136 hc1 w630299 hadm hadm hU hU' w763468
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hcR : k + 2 ≤ E.w229224 := le_trans (by omega) hE.1
    have w735590 : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.v153280 a E.top (E.w815037 r Y H)) (E.v153280 a E.top (E.w815037 r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.w429674 _ _).trans w752278
  calc dist (E.v153280 a E.top Y) (E.v153280 a E.top Y')
      ≤ dist (E.v153280 a E.top Y) (E.v153280 a E.top (E.w815037 r Y H)) +
          dist (E.v153280 a E.top (E.w815037 r Y H)) (E.v153280 a E.top (E.w815037 r Y' H)) +
          dist (E.v153280 a E.top (E.w815037 r Y' H)) (E.v153280 a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.v153280 a E.top (E.w815037 r Y' H))]
        linarith

end w920300.w541013.w714452

end
