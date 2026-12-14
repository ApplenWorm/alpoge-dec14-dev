module

public import P.M91504
public import P.M02951
public import P.M00967
public import P.M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w175363
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w299198 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → w354910 L)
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

theorem w745175 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : w131897 → Γ) (z : E.w.W.M.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      w369767 (fun ω => ((fun i => X i ω), V ω)) → E.v970510 z → v050344 V z →
      w530770 (E.S.v040221 (E.w158919 a q X)) (E.S.v040221 z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hST⟩ := w541013.v815277 (L := L) (k + κ)
  obtain ⟨c₂, hTS⟩ := w541013.w033484 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ν _ _ m a q _ X Γ _ V z hν w363919 w090455 hz hzV
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  have w463963 : E.v364617 c₂ := hE.mono (le_max_right _ _)
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have w180398 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg w019127.le κ
  have hε : (0 : ℝ) ≤ (E.Z ^ (k + κ))⁻¹ := by positivity
  suffices H : ∀ n : ℕ, ∀ {ν' : Type} [Fintype ν'] [DecidableEq ν'] (a' : ν' → w354910 L) (q' : ν' → ℕ)
      [∀ i, NeZero (q' i)] (X' : ∀ i, w131897 → w778835 E.w.D (q' i)), Fintype.card ν' ≤ n →
      (Fintype.card ν' : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a' i) (q' i)) →
      w369767 (fun ω => ((fun i => X' i ω), V ω)) →
      w530770 (E.S.v040221 (E.w158919 a' q' X')) (E.S.v040221 z) ≤ (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ by
    have h := H _ a q X le_rfl hν w363919 w090455
    have h2 : (Fintype.card ν : ℝ) * (E.Z ^ (k + κ))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right hν hε
    have h3 : E.Z ^ κ * (E.Z ^ (k + κ))⁻¹ = (E.Z ^ k)⁻¹ := by
      rw [show k + κ = κ + k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ w019127.ne'), one_mul]
    linarith
  intro n
  induction n with
  | zero =>
    intro ν' _ _ a' q' _ X' hc _ _ _
    have h0 : Fintype.card ν' = 0 := Nat.le_zero.mp hc
    haveI : IsEmpty ν' := Fintype.card_eq_zero_iff.mp h0
    have hs : E.w158919 a' q' X' = 0 := by
      unfold w541013.w158919
      simp [w381257]
    have hr : E.S.v040221 (0 : E.w.W.M.F) = 0 := by
      have h := w920300.w379801.w704844.w659298 (S := E.S) (0 : E.w.W.M.F)
      simp only [w225675, dist_self] at h
      exact dist_eq_zero.mp h
    rw [hs, hr, h0, Nat.cast_zero, zero_mul]
    simp only [w530770, w225675, dist_self]
    rw [dist_comm]
    norm_num
  | succ n ih =>
    intro ν' _ _ a' q' _ X' hc hν' hF hU
    rcases isEmpty_or_nonempty ν' with hem | w713276
    · exact ih a' q' X' (by rw [Fintype.card_eq_zero]; exact Nat.zero_le _) hν' hF hU
    obtain ⟨x⟩ := w713276
    have w513829 : E.w295295 X' := w063112.w812984 (E := fun ω i => X' i ω) (E' := V) hU
    have w035530 := w299198 E m a' q' X' w513829 hF x
    let T' : w131897 → ∀ z : {z // z ≠ x}, w778835 E.w.D (q' z.1) := fun ω z => X' z.1 ω
    have hP : w369767 (fun ω => (X' x ω, (T' ω, V ω))) :=
      w063112.w523873 hU ((Equiv.prodCongr (Equiv.piSplitAt x (fun z => w778835 E.w.D (q' z)))
        (Equiv.refl Γ)).trans (Equiv.prodAssoc _ _ _))
    have hU' : w369767 (fun ω => ((fun z : {z // z ≠ x} => X' z.1 ω), V ω)) :=
      w063112.w949131 (E := X' x) (E' := fun ω => (T' ω, V ω)) hP
    have hJs : E.w295295 (fun z : {z // z ≠ x} => X' z.1) := w063112.w812984 (E := T') (E' := V) hU'
    have hXs : ∀ z : {z // z ≠ x}, w369767 (X' z.1) :=
      fun z => ((w834876 (E := fun z : {z // z ≠ x} => X' z.1)).1 hJs).1 z
    have hcard : Fintype.card {z // z ≠ x} + 1 = Fintype.card ν' := by
      rw [← Fintype.card_option]
      exact Fintype.card_congr (Equiv.optionSubtypeNe x)
    have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
      le_trans (by exact_mod_cast (by omega : Fintype.card {z // z ≠ x} ≤ Fintype.card ν')) hν'
    have w213212 := ih (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1) (by omega) hcs
      (fun z => hF z.1) hU'
    have hT : ∀ z, w733139 E.w E.sc E.w229224 E.B m (a' z) :=
      fun z => ⟨(hF z).1, (hF z).2.1, E.g, E.w654594, E.w989337, (hF z).2.2.2.1⟩
    have w773370 : v050344 (fun ω => (T' ω, V ω))
        (E.w158919 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) :=
      (w920300.v476373.w185167 hJs _
        (fun z => E.ℛ.w252960 (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))
        (fun z => E.ℛ.fix (X' z.1) (hT z.1) (hF z.1).2.2.2.2 (hXs z))).mono
        (fun o o' h => congrArg Prod.fst h)
    have w684799 : v050344 (fun ω => (T' ω, V ω)) z := hzV.mono (fun o o' h => congrArg Prod.snd h)
    have htS : E.v970510 (E.w158919 (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1) (fun z => X' z.1)) := by
      have ht := hTS E w463963 (μ := Empty) m (fun z : {z // z ≠ x} => a' z.1) (fun z => q' z.1)
        (fun z => X' z.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs
        (by simpa using w180398) (fun z => hF z.1) hXs (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl)
        (fun j => j.elim)
      have h0 : ∀ u : Empty → E.w.W.M.F, w381257 Finset.univ u = 0 := fun u => by simp [w381257]
      simp only [one_smul, h0, w903466.w360789] at ht
      exact ht
    have hs := hST E w371426 m (q' x) (a' x) (X' x) (fun ω => (T' ω, V ω)) _ z (hF x) hP w773370 w684799 htS hz
    rw [w035530]
    have h1 : ((Fintype.card {z // z ≠ x} : ℝ) + 1) * (E.Z ^ (k + κ))⁻¹ ≤
        (Fintype.card ν' : ℝ) * (E.Z ^ (k + κ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard.le) hε
    rw [add_mul, one_mul] at h1
    linarith

end w920300.w541013.w175363

end
