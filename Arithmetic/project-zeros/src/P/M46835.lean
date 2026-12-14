module

public import P.M91504
public import P.M02951
public import P.M00967
public import P.M82776
public import P.M88534
public import P.M59184
public import P.M52599

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w295242
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w681315 (E : w541013 L) {Γ : Type} {Z : w131897 → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  suffices h : ∀ l : List σ, v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => w834850 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w181844.w005887 (hu x) ih

theorem w214899 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) (w513829 : E.w295295 X)
    (ha : ∀ z, E.w323743 m (a z) (q z)) (x : ι) :
    E.w158919 a q X = E.ℛ.w293067 (a x) (q x) (X x) ⊞₂
      E.w158919 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have w598021 : ∀ z, w369767 (X z) := fun z => ((w834876 (E := X)).1 w513829).1 z
  have hT : ∀ z, w733139 E.w E.sc E.w229224 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.w654594, E.w989337, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.w293067 (a z) (q z) (X z) with hy
  have hN : ∀ z, w521195 (y z) := fun z => E.ℛ.w252960 (X z) (hT z) (ha z).2.2.2.2 (w598021 z)
  have hF : ∀ z, v050344 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (w598021 z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have w757178 : w369767 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    w063112.w523873 w513829 (Equiv.piCongrLeft (fun z => w778835 E.w.D (q z)) e).symm
  have h1 := w920300.v476373.w222469 w513829 y hN hF e
  have h2 := w920300.v476373.w352778 w757178 (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold w541013.w158919
  rw [← h1, h2]
  rfl

theorem w571668 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (κ r : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hr : (r : ℝ) ≤ E.Z ^ 3) : Real.log (Fintype.card (ι → w778835 E.w.D (E.P ^ r))) ≤ E.Z ^ (κ + 5) := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hD : Nonempty E.w.D := E.w.ω.index_nonempty
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have w513159 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP : (E.P : ℝ) ≤ E.Z := (le_self_pow₀ (by linarith) Fintype.card_ne_zero).trans w513159
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) hP2 _
    linarith
  have w011886 : Real.log E.P ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcard : (Fintype.card (ι → w778835 E.w.D (E.P ^ r)) : ℝ) =
      ((E.P : ℝ) ^ r) ^ (Fintype.card E.w.D * Fintype.card ι) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring
  rw [hcard, Real.log_pow, Real.log_pow]
  have w823810 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have w019127 : 0 ≤ E.Z := by linarith
  calc ((Fintype.card E.w.D * Fintype.card ι : ℕ) : ℝ) * (r * Real.log E.P)
      = (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * ((r : ℝ) * Real.log E.P)) := by push_cast; ring
    _ ≤ E.Z ^ κ * (E.Z * (E.Z ^ 3 * E.Z)) := by
        gcongr
    _ = E.Z ^ (κ + 5) := by ring

theorem w716519 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → w354910 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r))
      (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.w323743 m (b i) (q i)) → (∀ i, E.w323743 m (c i) (q i)) →
      (∀ i, E.v886155 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      w530770 (E.S.v040221 (E.w158919 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top))) ≤ w530770 (E.S.v040221 (w851296 E.w.W (fun ω (i : ι) => D i ω))) (E.S.v040221 (E.w158919 c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := w541013.v815277 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := w541013.w033484 (L := L) (κ + 5)
  obtain ⟨c₃, w001722⟩ := w983074.w644046 (L := L)
  obtain ⟨c₄, w417225⟩ := w184827.w464910 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc w910240 htop hU
  haveI : E.w.W.IsDense := Ext.w175832 E.w.toExt
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w180398 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 5) :=
    hι.trans (pow_le_pow_right₀ w081952 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set w286322 : w131897 → (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with w795290
  obtain ⟨w815779, w329765, w258592⟩ := w250976.1 hU
  obtain ⟨w575570, w774246, w684261⟩ := w250976.1 w329765
  have hU' : w369767 (fun ω => ((fun i => fun j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))), w286322 ω)) := by
    let e : ((∀ i, w778835 E.w.D (q i)) × (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r))) ≃
        ((∀ i, w778835 E.w.D (q i)) × (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (q i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact w063112.w523873 hU e
  have w449104 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ w081952 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have w286941 : ∀ i, w369767 (E.w302592 r (D i) (H i) E.top) := by
    intro i
    refine w417225 E w486294 r (D i) (H i) hr (w250976.2 ⟨((w834876 (E := D)).1 w575570).1 i,
      ((w834876 (E := H)).1 w774246).1 i, ?_⟩)
    exact w684261.mono (fun o o' h => congrFun h i) (fun o o' h => congrFun h i)
  have w741948 : ∀ i, E.w323743 m (c i) E.top := by
    intro i
    obtain ⟨h1, h2, h3, w408410, -⟩ := hc i
    have w053036 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have w419551 : q i ≤ E.top :=
      (Nat.le_mul_of_pos_right (q i) (Nat.pos_of_ne_zero (NeZero.ne E.Υ))).trans (htop i)
    have hq : (q i : ℝ) ≤ E.top := by exact_mod_cast w419551
    obtain ⟨s1, s2, -⟩ := w910240 i
    have w941848 : E.v886155 m r E.top := ⟨s1.trans hq, s2.trans w419551, Or.inr rfl⟩
    exact ⟨h1, h2, h3, w408410, w001722 E w530396 m r E.top h1 h3 h2 hr w941848⟩
  have w251034 : ∀ i, w733139 E.w E.sc E.w229224 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.w654594, E.w989337, (hc i).2.2.2.1⟩
  set v := E.w158919 c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top) with w573381
  have w639781 : v050344 w286322 v := by
    refine w681315 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (w251034 i) (w741948 i).2.2.2.2 (w286941 i)).mono ?_
    intro o o' h
    have hD : D i o = D i o' := congrFun (congrArg Prod.fst h) i
    have hH : H i o = H i o' := congrFun (congrArg Prod.snd h) i
    show E.w302592 r (D i) (H i) E.top o = E.w302592 r (D i) (H i) E.top o'
    unfold w541013.w302592 w541013.v163401
    simp only [v690086.w178017.w623945, hD, hH]
  have w674706 : E.v970510 v := by
    have ht := hTS E w463963 (μ := Empty) m c (fun _ => E.top) (fun i => E.w302592 r (D i) (H i) E.top)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) w180398 (by simp; positivity) w741948 w286941
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
    simp only [one_smul, h0, w903466.w360789] at ht
    exact ht
  set w406886 := w851296 E.w.W (fun ω (i : ι) => D i ω) with w184031
  have w024618 : v050344 w286322 w406886 := (w866599 w575570.1).mono (fun o o' h => congrArg Prod.fst h)
  have w033918 : w521195 w406886 := w386961 w575570.1
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → w354910 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, w131897 → w778835 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a' i) (q' i)) →
      w369767 (fun ω => ((fun i => X'' i ω), w286322 ω)) →
      w530770 (E.S.v040221 (E.w158919 a' q' X'' ⊞₂ w406886)) (E.S.v040221 v) ≤
        w530770 (E.S.v040221 w406886) (E.S.v040221 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) le_rfl hι hb hU'
    have h2 : (Fintype.card ι : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hι hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X'' hcd _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hcd
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.w158919 a' q' X'' = 0 := by
      unfold w541013.w158919
      simp [w381257]
    rw [hs, w903466.w305512, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF w371901
    rcases isEmpty_or_nonempty ν' with hem | w713276
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF w371901
    obtain ⟨x⟩ := w713276
    have w513829 : E.w295295 X'' := w063112.w812984 (E := fun ω i => X'' i ω) (E' := w286322) w371901
    have w035530 := w214899 E m a' q' X'' w513829 hF x
    let T' : w131897 → (∀ z : {z // z ≠ x}, w778835 E.w.D (q' z.1)) × _ := fun ω => ((fun z => X'' z.1 ω), w286322 ω)
    have hP : w369767 (fun ω => (X'' x ω, T' ω)) :=
      w063112.w523873 w371901 ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => w778835 E.w.D (q' z)))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    have w315701 : w369767 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), w286322 ω)) :=
      w063112.w949131 (E := X'' x) (E' := T') hP
    have hJs : E.w295295 (fun z : {z // z ≠ x} => X'' z.1) :=
      w063112.w812984 (E := fun ω (z : {z // z ≠ x}) => X'' z.1 ω) (E' := w286322) w315701
    have hXs : ∀ z : {z // z ≠ x}, w369767 (X'' z.1) :=
      fun z => ((w834876 (E := fun z : {z // z ≠ x} => X'' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have w213212 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) (by omega) hcs
      (fun z => hF z.1) w315701
    have hT : ∀ z, w733139 E.w E.sc E.w229224 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.w654594, E.w989337, (hF z).2.2.2.1⟩
    set w433116 := E.w158919 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X'' z.1) with w220781
    have w773370 : v050344 T' w433116 :=
      (w920300.v476373.w185167 hJs _
        (fun z => E.ℛ.w252960 (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X'' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have w365351 : v050344 T' w406886 := w024618.mono (fun o o' h => congrArg Prod.snd h)
    have w211637 : v050344 T' v := w639781.mono (fun o o' h => congrArg Prod.snd h)
    have w495200 : w369767 (X'' x) := ((w834876 (E := X'')).1 w513829).1 x
    have w374197 : w521195 (E.ℛ.w293067 (a' x) (q' x) (X'' x)) := E.ℛ.w252960 (X'' x) (hT x) (hF x).2.2.2.2 w495200
    have w644548 : v050344 (X'' x) (E.ℛ.w293067 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 w495200
    have w812489 := (w408906 (w250976.1 hP).2.2 w374197 w644548 w773370 w365351).2
    have w285409 : E.v970510 (w433116 ⊞₂ w406886) := by
      have ht := hTS E w463963 (μ := Unit) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X'' z.1) (fun _ => ι → w778835 E.w.D (E.P ^ r)) (fun _ ω i => D i ω) (fun _ => 1) (fun _ => 1)
        (hcs.trans (pow_le_pow_right₀ w081952 (by omega))) (by simp; exact one_le_pow₀ w081952)
        (fun z => hF z.1) hXs (fun _ => w575570) (fun _ => w571668 E κ r hι hr) (fun _ => le_rfl)
        (fun _ => le_rfl)
      simp only [one_smul, w080701.w975095, Finset.card_univ, Fintype.card_unit, Nat.cast_one] at ht
      rw [w220781, w184031]
      unfold w541013.w158919
      exact ht
    have hs := hST E w371426 m (q' x) (a' x) (X'' x) T' (w433116 ⊞₂ w406886) v (hF x) hP (w181844.w005887 w773370 w365351)
      w211637 w285409 w674706
    rw [w035530, ← w812489]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end w920300.w541013.w295242

end
