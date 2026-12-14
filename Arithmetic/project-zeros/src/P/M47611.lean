module

public import P.M91504
public import P.M44247
public import P.M21962
public import P.M37888
public import P.M59972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w583152 {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem w210687 (E : w541013 L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w512847 (by norm_num)
  exact_mod_cast (hr.trans w329684).trans (Nat.le_ceil _)

theorem w855587 (E : w541013 L) (r : ℕ) (X : w131897 → w778835 E.w.D (E.P ^ r)) (o : w131897) : E.v163401 r X o = X o :=
  w147857 (E.w.v072991 1) (X o)

theorem w486006 (E : w541013 L) (r : ℕ) {q'' : ℕ} (Ê : w131897 → w778835 E.w.D (E.P ^ r))
    (H : w131897 → w778835 E.w.D q'') (N : ℕ) :
    E.w302592 r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [w541013.w302592, w855587]

def w088146 (E : w541013 L) (r : ℕ) : w778835 E.w.D (E.P ^ r) × w778835 E.w.D (E.w430760 r) → w778835 E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem w448749 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.w430760 r)) :
    a.val + E.P ^ r * b.val < E.top :=
  w583152 E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem w889356 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (w088146 E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [w088146] at h1
      rw [ZMod.val_cast_of_lt (w448749 E hr _ _), ZMod.val_cast_of_lt (w448749 E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [w778835, Nat.card_prod, Nat.card_fun, Nat.card_zmod, w541013.w430760, w541013.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem w220964 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : w131897 → w778835 E.w.D (E.P ^ r)}
    {H : w131897 → w778835 E.w.D (E.w430760 r)} (h : w369767 (fun ω => (Ê ω, H ω))) : w369767 (E.w302592 r Ê H E.top) := by
  have h1 := w063112.w523873 h (Equiv.ofBijective _ (w889356 E hr))
  rw [w486006]
  exact h1

theorem w588201 (E : w541013 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : w131897 → w778835 E.w.D (E.P ^ r))
    (H : w131897 → w778835 E.w.D (E.w430760 r)) (o : w131897) :
    E.w.w623945 1 (E.w302592 r Ê H E.top) o = E.w.w623945 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H o := by
  rw [w486006]
  show w883580.Field.w136914 _ _ = w883580.Field.w136914 _ _ + _ * w883580.Field.w136914 _ _
  simp only [w883580.Field.w136914, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (w448749 E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem w852044 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H : w131897 → w778835 E.w.D (E.w430760 r))
      (A : w131897 → w778835 E.w.D E.top), E.w323743 m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      w369767 (fun ω => (Ê ω, H ω)) → w369767 A →
      v780494 (fun ω => E.w.w623945 1 A ω ≠ E.w.w623945 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.v153280 a E.top A) (E.v153280 a E.top (E.w302592 r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A w604799 hr w723688 hA hpr
  have w922055 := w210687 E hr
  have hX' := w220964 E w922055 w723688
  have ha : w733139 E.w E.sc E.w229224 E.B m a := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have hq : w668408 E.w E.sc m E.top := w604799.2.2.2.2
  have hc : 1 ≤ E.w229224 := le_trans (by norm_num) hE.1
  have w763468 : v780494 (fun o => E.w.w623945 1 A o ≠ E.w.w623945 1 (E.w302592 r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [w063112.w262259 (B := fun o => E.w.w623945 1 A o ≠ E.w.w623945 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.w623945 1 H o) fun o => by rw [w588201 E w922055]]
    linarith [E.sc.w282656]
  have hd := w920300.v476373.w561136 E.ℛ hc ha hq hq hA hX' w763468
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.w487912
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.w654594.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hE.1))
  calc dist (E.v153280 a E.top A) (E.v153280 a E.top (E.w302592 r Ê H E.top))
      ≤ dist (E.ℛ.w293067 a E.top A) (E.ℛ.w293067 a E.top (E.w302592 r Ê H E.top)) := w920300.w379801.w704844.w167573 E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem w005887 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L) (Ê : w131897 → w778835 E.w.D (E.P ^ r)) (H₁ H₂ : w131897 → w778835 E.w.D (E.w430760 r)),
      E.w323743 m a E.top → (r : ℝ) ≤ E.Z ^ 3 → w369767 (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      v050344 (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.v153280 a E.top (E.w302592 r Ê H₁ E.top) ⊞₂ E.v153280 a E.top (E.w302592 r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ w604799 hr hU g hg
  have w922055 := w210687 E hr
  have ha : w733139 E.w E.sc E.w229224 E.B m a := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have hq : w668408 E.w E.sc m E.top := w604799.2.2.2.2
  obtain ⟨w943045, hH, hI⟩ := (w250976 (E := Ê) (E' := v908891 H₁ H₂)).mp hU
  have w723688 : ∀ {H : w131897 → w778835 E.w.D (E.w430760 r)}, w704569 H (v908891 H₁ H₂) → w369767 H →
      w369767 (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (w250976 (E := Ê)).mpr ⟨w943045, hu, hI.mono (w063112.w656511 Ê) hf⟩
  have hX₁ := w220964 E w922055 (w723688 (w063112.w918754 H₁ H₂) (w063112.w812984 hH))
  have hX₂ := w220964 E w922055 (w723688 (w063112.w240671 H₁ H₂) (w063112.w949131 hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [w205776, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have w573381 : ∀ {H : w131897 → w778835 E.w.D (E.w430760 r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      w205776 g (E.w302592 r Ê H E.top) = E.w302592 r Ê H E.top := by
    intro H w837062
    rw [w486006]
    funext ω
    simp only [w205776, Function.comp_apply]
    rw [(hcomp ω).1, w837062 ω]
  have hf₁ := E.ℛ.fix (E.w302592 r Ê H₁ E.top) ha hq hX₁ g (w573381 fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.w302592 r Ê H₂ E.top) ha hq hX₂ g (w573381 fun ω => (hcomp ω).2.2)
  show g • (E.S.v040221 _ ⊞₂ E.S.v040221 _) = E.S.v040221 _ ⊞₂ E.S.v040221 _
  rw [w497732, ← w920300.w379801.w136935 E.S g, ← w920300.w379801.w136935 E.S g, hf₁, hf₂]

end w920300.w541013.w184827

end
