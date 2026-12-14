module
public import P.M58192
public import P.M26608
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
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w547082

theorem w681315 (E : w541013 L) {Γ : Type} {Z : w131897 → Γ} {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  suffices h : ∀ l : List σ, v050344 Z ((l.map u).foldr (· ⊞₂ ·) 0) from h s.toList
  intro l
  induction l with
  | nil => exact fun g _ => w834850 g
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact w181844.w005887 (hu x) ih

end w547082

namespace w547082

theorem w850631 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L)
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

end w547082

namespace w621177

theorem w193385 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → w354910 L) (s : w354910 L) (G : Matrix ι ι ℤ)
      (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)] [∀ i, NeZero (w989692 i)]
      (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.w323743 m (a i) (w388578 i)) → (∀ i, E.w323743 m s (w989692 i)) → (∀ i, E.w323743 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ w388578 i) → (∀ i, E.P ^ r ∣ w989692 i) → (∀ i, w989692 i * E.Υ ≤ w388578 i) → (∀ i, w388578 i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      w530770 (E.S.v040221 (E.w158919 a w388578 (fun i => w042137 (X i) (D i)) ⊞₂ E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D H))) ≤
        w530770 (E.S.v040221 (E.w158919 (fun _ => s) w989692 D)) (E.S.v040221 (E.w158919 c (fun _ => E.top) (w073079 E G r D H))) +
          (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := w541013.v815277 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := w541013.w033484 (L := L) (κ + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r a c s G w388578 w989692 _ _ X D H hι hr _ w557112 ha hs hc _ w883164 _ _ hU
  haveI : E.w.W.IsDense := Ext.w175832 E.w.toExt
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w180398 : (Fintype.card ι : ℝ) ≤ E.Z ^ (κ + 1) :=
    hι.trans (pow_le_pow_right₀ w081952 (by omega))
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  set w286322 : w131897 → (∀ i, w778835 E.w.D (w989692 i)) × (ι → w778835 E.w.D (E.w430760 r)) :=
    fun ω => ((fun i => D i ω), (fun i => H i ω)) with w795290
  obtain ⟨_, w329765, _⟩ := w250976.1 hU
  obtain ⟨w575570, _, _⟩ := w250976.1 w329765
  have w793388 : ∀ i, w369767 (D i) := fun i => ((w834876 (E := D)).1 w575570).1 i
  have hU' : w369767 (fun ω => ((fun i => w042137 (X i) (D i) ω), w286322 ω)) := by
    let e : ((∀ i, w778835 E.w.D (w388578 i)) × (∀ i, w778835 E.w.D (w989692 i)) × (ι → w778835 E.w.D (E.w430760 r))) ≃
        ((∀ i, w778835 E.w.D (w388578 i)) × (∀ i, w778835 E.w.D (w989692 i)) × (ι → w778835 E.w.D (E.w430760 r))) :=
      { toFun := fun p => (fun i j => p.1 i j - (((p.2.1 i j).val : ℕ) : ZMod (w388578 i)), p.2)
        invFun := fun p => (fun i j => p.1 i j + (((p.2.1 i j).val : ℕ) : ZMod (w388578 i)), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    exact w063112.w523873 hU e
  have w449104 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ w081952 (by norm_num))
    exact_mod_cast this.trans (Nat.le_ceil _)
  have w161208 : E.w295295 (w073079 E G r D H) := w857564.w249209 E G r D H w449104 w883164 w557112 w329765
  have w286941 : ∀ i, w369767 (w073079 E G r D H i) := fun i => ((w834876 (E := w073079 E G r D H)).1 w161208).1 i
  have w251034 : ∀ i, w733139 E.w E.sc E.w229224 E.B m (c i) :=
    fun i => ⟨(hc i).1, (hc i).2.1, E.g, E.w654594, E.w989337, (hc i).2.2.2.1⟩
  have w941848 : ∀ i, w733139 E.w E.sc E.w229224 E.B m s :=
    fun i => ⟨(hs i).1, (hs i).2.1, E.g, E.w654594, E.w989337, (hs i).2.2.2.1⟩
  set v := E.w158919 c (fun _ => E.top) (w073079 E G r D H) with w573381
  have w639781 : v050344 w286322 v := by
    refine w547082.w681315 E _ _ fun i => ?_
    refine (E.ℛ.fix _ (w251034 i) (hc i).2.2.2.2 (w286941 i)).mono ?_
    intro o o' h
    have hD : ∀ j, D j o = D j o' := fun j => congrFun (congrArg Prod.fst h) j
    have hH : ∀ j, H j o = H j o' := fun j => congrFun (congrArg Prod.snd h) j
    show w073079 E G r D H i o = w073079 E G r D H i o'
    unfold w073079 w541013.w943211 w541013.v163401
    simp only [v690086.w178017.w623945, hD, hH]
  have w674706 : E.v970510 v := by
    have ht := hTS E w463963 (μ := Empty) m c (fun _ => E.top) (w073079 E G r D H)
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) w180398 (by simp; positivity) hc w286941
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
    simp only [one_smul, h0, w903466.w360789] at ht
    exact ht
  set B := E.w158919 (fun _ => s) w989692 D with hB
  have w862237 : v050344 w286322 B :=
    w547082.w681315 E _ _ fun i =>
      (E.ℛ.fix (D i) (w941848 i) (hs i).2.2.2.2 (w793388 i)).mono (fun o o' h => congrFun (congrArg Prod.fst h) i)
  suffices Hyp : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → w354910 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X'' : ∀ i, w131897 → w778835 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a' i) (q' i)) →
      w369767 (fun ω => ((fun i => X'' i ω), w286322 ω)) →
      w530770 (E.S.v040221 (E.w158919 a' q' X'' ⊞₂ B)) (E.S.v040221 v) ≤
        w530770 (E.S.v040221 B) (E.S.v040221 v) + (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := Hyp _ a w388578 (fun i => w042137 (X i) (D i)) le_rfl hι ha hU'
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
    have hs0 : E.w158919 a' q' X'' = 0 := by
      unfold w541013.w158919
      simp [w381257]
    rw [hs0, w903466.w305512, h0, Nat.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    intro ν' _ _ a' q' _ X'' hcd hν' hF w371901
    rcases isEmpty_or_nonempty ν' with hem | w713276
    · exact ih a' q' X'' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF w371901
    obtain ⟨x⟩ := w713276
    have w513829 : E.w295295 X'' := w063112.w812984 (E := fun ω i => X'' i ω) (E' := w286322) w371901
    have w035530 := w547082.w850631 E m a' q' X'' w513829 hF x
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
    have w605284 : v050344 T' B := w862237.mono (fun o o' h => congrArg Prod.snd h)
    have w211637 : v050344 T' v := w639781.mono (fun o o' h => congrArg Prod.snd h)
    have w495200 : w369767 (X'' x) := ((w834876 (E := X'')).1 w513829).1 x
    have w374197 : w521195 (E.ℛ.w293067 (a' x) (q' x) (X'' x)) := E.ℛ.w252960 (X'' x) (hT x) (hF x).2.2.2.2 w495200
    have w644548 : v050344 (X'' x) (E.ℛ.w293067 (a' x) (q' x) (X'' x)) := E.ℛ.fix (X'' x) (hT x) (hF x).2.2.2.2 w495200
    have w812489 := (w408906 (w250976.1 hP).2.2 w374197 w644548 w773370 w605284).2
    have w285409 : E.v970510 (w433116 ⊞₂ B) := by
      let Q : {z // z ≠ x} ⊕ ι → ℕ := Sum.elim (fun z => q' z.1) w989692
      let A : {z // z ≠ x} ⊕ ι → w354910 L := Sum.elim (fun z => a' z.1) (fun _ => s)
      haveI hQ : ∀ i, NeZero (Q i) := fun i => match i with
        | .inl z => (inferInstance : NeZero (q' z.1))
        | .inr i => (inferInstance : NeZero (w989692 i))
      let w220291 : ∀ i, w131897 → w778835 E.w.D (Q i) := fun i =>
        Sum.rec (motive := fun i => w131897 → w778835 E.w.D (Q i)) (fun z => X'' z.1) (fun i => D i) i
      have hAD : w369767 (fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω))) := by
        have h1 := w063112.w523873 w315701 (Equiv.prodAssoc _ _ _).symm
        exact w063112.w812984 (E := fun ω => ((fun z : {z // z ≠ x} => X'' z.1 ω), (fun i => D i ω)))
          (E' := fun ω (i : ι) => H i ω) h1
      have w422429 : w369767 (fun o i => w220291 i o) := by
        have h := w063112.w523873 hAD (Equiv.sumPiEquivProdPi (fun i => w778835 E.w.D (Q i))).symm
        convert h using 1
        funext o i
        cases i <;> rfl
      have w908779 : ∀ i, w369767 (w220291 i) := fun i => ((w834876 (E := w220291)).1 w422429).1 i
      have hFs : ∀ i, E.w323743 m (A i) (Q i) := by
        rintro (z | i)
        · exact hF z.1
        · exact hs i
      have hTs : ∀ i, w733139 E.w E.sc E.w229224 E.B m (A i) :=
        fun i => ⟨(hFs i).1, (hFs i).2.1, E.g, E.w654594, E.w989337, (hFs i).2.2.2.1⟩
      have w328037 : ∀ i, w521195 (E.ℛ.w293067 (A i) (Q i) (w220291 i)) :=
        fun i => E.ℛ.w252960 (w220291 i) (hTs i) (hFs i).2.2.2.2 (w908779 i)
      have w726112 : ∀ i, v050344 (w220291 i) (E.ℛ.w293067 (A i) (Q i) (w220291 i)) :=
        fun i => E.ℛ.fix (w220291 i) (hTs i) (hFs i).2.2.2.2 (w908779 i)
      have hsplit := w920300.v476373.w490051 w422429 (fun i => E.ℛ.w293067 (A i) (Q i) (w220291 i)) w328037 w726112
      have w009678 : (Fintype.card ({z // z ≠ x} ⊕ ι) : ℝ) ≤ E.Z ^ (κ + 1) := by
        rw [Fintype.card_sum, Nat.cast_add, pow_succ]
        have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
        have h2 : 2 * E.Z ^ κ ≤ E.Z ^ κ * E.Z := by nlinarith [pow_pos w019127 κ]
        linarith
      have ht := hTS E w463963 (μ := Empty) m A Q w220291 (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0)
        w009678 (by simp; positivity) hFs w908779 (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
      have ht' : E.v970510 (w381257 Finset.univ fun i => E.ℛ.w293067 (A i) (Q i) (w220291 i)) := by
        simpa only [one_smul, h0, w903466.w360789] using ht
      rw [hsplit] at ht'
      rw [w220781, hB]
      unfold w541013.w158919
      exact ht'
    have hs1 := hST E w371426 m (q' x) (a' x) (X'' x) T' (w433116 ⊞₂ B) v (hF x) hP (w181844.w005887 w773370 w605284)
      w211637 w285409 w674706
    rw [w035530, ← w812489]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end w621177

end w920300.w541013

end
