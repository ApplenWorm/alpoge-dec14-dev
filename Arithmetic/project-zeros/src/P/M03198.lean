module

public import P.M15920
public import P.M14346
public import P.M02951
public import P.M00967

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w080783 {X : Type*} [MetricSpace X] [w903466 X] (x y : X) : w530770 x y = w530770 y x := by
  unfold w530770
  rw [dist_comm]
  ring

theorem w398555 (E : w541013 L) : E.v500975 0 = 0 := by
  funext τ k μ
  simp [w541013.v500975]

theorem w335864 (E : w541013 L) {m r i : ℕ} {G : ℕ → w263970 L} (hG : E.v524605 m r G) (hi : i ≤ r) :
    E.v887503 m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem w291453 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L)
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

theorem w355825 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      (∀ i, w369767 (X i)) → E.v970510 (E.w158919 a q X) := by
  intro κ
  obtain ⟨c, h⟩ := w541013.w033484 (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have w512847 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.w472339) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using w512847) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
  simp only [one_smul, h0, w903466.w360789] at ht
  exact ht

theorem w555427 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → w192698 E m r₁ r₂ F F' → w262670 E m r₁ r₂ t q → E.w295295 X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.w039934 F F' t q X ≤
        E.w039934 F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, w237077⟩ := w541013.v815277 (L := L) k
  obtain ⟨c₂, w985800⟩ := w355825 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP w513829 hx
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w604799 : ∀ {G : ℕ → w263970 L} {r i : ℕ}, E.v524605 m r G → i ≤ r → ∀ z, E.w323743 m (E.v500975 (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, w094313.w918175 E (w335864 E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.w323743 m (E.v500975 (F (t z).1)) (q z) := fun z => w604799 hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.w323743 m (E.v500975 (F' (t z).2)) (q z) := fun z => w604799 hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : w131897 → ∀ z : {z // z ≠ x}, w778835 E.w.D (q z.1) := fun ω z => X z.1 ω
  have w254772 : w369767 (fun ω => (X x ω, T' ω)) :=
    w063112.w523873 w513829 (Equiv.piSplitAt x (fun z => w778835 E.w.D (q z)))
  have hJs : E.w295295 (fun z : {z // z ≠ x} => X z.1) := w063112.w949131 (E := X x) (E' := T') w254772
  have hXs : ∀ z : {z // z ≠ x}, w369767 (X z.1) :=
    fun z => ((w834876 (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → w354910 L, (∀ z, E.w323743 m (a z) (q z)) →
      v050344 T' (E.w158919 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    w920300.v476373.w185167 hJs _
      (fun z => E.ℛ.w252960 (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.w654594, E.w989337, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.w654594, E.w989337, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have w111155 : ∀ a : ι → w354910 L, (∀ z, E.w323743 m (a z) (q z)) →
      E.v970510 (E.w158919 (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => w985800 E w463963 m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → w354910 L := fun z => E.v500975 (F (t z).1)
  let b₁ : ι → w354910 L := fun z => E.v500975 (F' (t z).2)
  unfold w541013.w039934
  rw [w291453 E m a₁ q X w513829 ha x, w291453 E m b₁ q X w513829 hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.w293067 (E.v500975 (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, w398555, E.ℛ.zero]
    rw [h0, w903466.w305512, w080783]
    refine (w237077 E w371426 m (q x) (E.v500975 (F' (t x).2)) (X x) T' _ _ (hb x) w254772 (hfix b₁ hb) (hfix a₁ ha)
      (w111155 b₁ hb) (w111155 a₁ ha)).trans (le_of_eq ?_)
    rw [w080783]
  · have h0 : E.ℛ.w293067 (E.v500975 (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, w398555, E.ℛ.zero]
    rw [h0, w903466.w305512]
    exact w237077 E w371426 m (q x) (E.v500975 (F (t x).1)) (X x) T' _ _ (ha x) w254772 (hfix a₁ ha) (hfix b₁ hb)
      (w111155 a₁ ha) (w111155 b₁ hb)

end w920300.w541013.w983074

end
