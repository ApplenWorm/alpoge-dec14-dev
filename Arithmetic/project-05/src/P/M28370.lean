import P.M57609
import P.M50951
import P.M50206

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380 (w646443 v080436 w733344 w420888 w207321 w478944 w957165 w340883)
open w357961.w560388.w846893 (v973332)

private theorem w870226 {L : Type*} [w694147 L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (w512847 : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := w919496.w472769 (inf_le_inf_left E w512847)
  have h₂ := w919496.w181751 E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := w919496.w391512 (Y ⊔ V') T
  have h₄ := w694147.w919790 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    w919496.w472769 (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem w750709 {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section w237707
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w416544 {g : M.tov747052.w775052} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.w884235 (g ^ n) ⊥) :
    w553964 (A.v945542 (Polynomial.aeval g f) : M.Sub Unit) = w553964 A := by
  have w073250 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := w073250.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.w884235 (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.w830938 _).ge.trans ?_)
    rw [← one]
    refine (Sub.w588601 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.w135733] <;>
      refine (Sub.w316784 _ ((Sub.w702029 _).l_le ?_)).trans (Sub.w257148 _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [w193360 (Polynomial.aeval g f) A, bot, w629957, add_zero]

private theorem w416304 {g : M.tov747052.w775052} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.w884235 (g ^ n) ⊥) (h : ∀ i ≤ n, A.v945542 (g ^ i) ≤ B) :
    A.v945542 (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.w962122 fun i _ => (Sub.w245241 _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.w135733]
    exact ((Sub.w316784 _ ((Sub.w702029 _).l_le hA)).trans (Sub.w257148 _).le).trans bot_le

private theorem w242075 {g : M.tov747052.w775052} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.v945542 g ≤ A) : A.v945542 (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.v945542 (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.w830938]
    | succ i ih =>
      rw [pow_succ, Sub.w135733]
      exact (Sub.w316784 _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.w962122 fun i _ => (Sub.w245241 _ _ _).trans (pow i)

private theorem w841902 {ι : Type} {G : w420888 M ι} {S : M.Sub Unit} (hS : G.v897839 S)
    (s : Set ι) : S.v945542 (G.v780494 s) ≤ S := by
  classical
  unfold w420888.v780494 Finsupp.sum
  refine Sub.w962122 fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.w661116 S).trans_le bot_le
private theorem w877779 {ι : Type} {G : w420888 M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.tov747052.w775052} (hU : (G.v121055 U).v945542 g ≤ G.v121055 U)
    (w107961 : (G.v121055 (H ∪ U)).v945542 g ≤ G.v121055 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (w184933 : A ≤ G.v121055 H)
    (hA : A ≤ Sub.w884235 (g ^ h) ⊥) :
    w553964 A = w553964 ((A.v945542 (Polynomial.aeval g f)).v945542 (G.v780494 H)) := by
  set F := Polynomial.aeval g f with hF
  have w020030 : ∀ s, G.v780494 s * G.v780494 s = G.v780494 s := fun s => by rw [G.w051792, Set.inter_self]
  set B := A ⊓ Sub.w884235 (G.v780494 H * F) ⊥ with hB
  have w873894 : B.v945542 F ≤ G.v121055 U := by
    rw [Sub.w457725]
    intro x hx
    have h₁ := w242075 f w107961
      ⟨x, (inf_le_left.trans (w184933.trans (G.w020777 fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.v780494 H).1 (F.1 (x ())) = 0 := congrFun (Sub.v860310.1 (Sub.w100211.1 hx.2)) ()
    change _ ∈ (Sub.v945542 (G.v780494 (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.v945542 (G.v780494 U) ⊤).1
    rw [Sub.w275936 (w020030 _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.w513361 hdisj] at h₃
    change (G.v780494 H).1 (F.1 (x ())) + (G.v780494 U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have w073250 : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := w073250.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have w896707 : B ≤ G.v121055 U := by
    refine (Sub.w830938 B).ge.trans ?_
    rw [← one]
    refine (Sub.w588601 _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.w135733]
    · exact (Sub.w316784 _ w873894).trans (w242075 u hU)
    · exact (Sub.w316784 _ ((Sub.w702029 _).l_le (inf_le_left.trans hA))).trans
        ((Sub.w257148 _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans w184933) w896707
    rwa [← G.v838377, hdisj.inter_eq, G.v538152, le_bot_iff] at h₁
  have h₁ := w193360 (G.v780494 H * F) A
  rwa [← hB, hB0, w629957, add_zero, Sub.w135733] at h₁
end w237707

section w633124
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem w095085 (t : v973332 dep → ℕ) (β β' : v973332 dep) (i : ℕ) :
    w614340 p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      w614340 p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold w614340
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem w210395 (Z : w404550 p dep) (β : v973332 dep) (k : ℕ) (t : v973332 dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.w727026, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem w229621 (Z : w404550 p dep) (β : v973332 dep) (i : ℕ)
    {H H' : Set (v973332 dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : v973332 dep → ℕ,
      (∀ β', w614340 p t' β' = w614340 p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.v121055 H).v945542 ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.v121055 H' := by
  rw [← pow_mul]
  refine (Z.G.w651474 (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.w020777 ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, w210395]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (w095085 t β · i)
end w633124


theorem w250036 : w026672 := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (v973332 dep)
  set P := v394629 b n a e σ
  obtain ⟨w484094, w262005, -, w124770, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have w767044 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, w029106, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (v973332 dep → ℕ) := {t | ∀ β', w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (v973332 dep → ℕ) := {t | (∀ β' ≠ β, w614340 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ w614340 p t β}
  have w794317 : ∀ t ∈ H, w614340 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(w794317 t ht).2, hu.2]
  set V := S.Z.G.v121055 H ⊓ Sub.w884235 (S.Z.ν β ^ (q * h)) ⊥
  have w441061 : V ≤ Sub.w884235 (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have w674590 : V ≤ S.Z.G.v121055 H := inf_le_left
  have w492985 : (S.Z.G.v121055 U).v945542 g ≤ S.Z.G.v121055 U := by
    have := w229621 S.Z.tow404550 β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' w713276 => ?_, ?_⟩
      · simp only [ht' β', w713276, ↓reduceIte, add_zero]
        exact ht.1 β' w713276
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have w107961 : (S.Z.G.v121055 (H ∪ U)).v945542 g ≤ S.Z.G.v121055 (H ∪ U) := by
    have := w229621 S.Z.tow404550 β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, w614340 p t' β' = w614340 p t β' := fun β' w713276 => by
        simp only [ht' β', w713276, ↓reduceIte, add_zero]
      have top : w614340 p t' β = w614340 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : w614340 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | w713276
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(w794317 t ht).1], hlt⟩
          · rw [other β' w713276]
            exact ht β'
        · exact Or.inr ⟨fun β' w713276 => (other β' w713276).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' w713276 => (other β' w713276).symm ▸ ht.1 β' w713276, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : w553964 V = w553964 ((V.v945542 F).v945542 (S.Z.G.v780494 H)) :=
    w877779 hdisj w492985 w107961 w029106 w674590 w441061
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set w461455 := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.w682062 ∩ {ω : v080436 (v973332 dep) | a₀ ≤ (ω β).1}
  set w277572 := P.w682062 ∩ {ω : v080436 (v973332 dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : v080436 (v973332 dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have w844054 : MeasurableSet (P.w682062 : Set (v080436 (v973332 dep))) := P.w041753
  have w579957 : MeasurableSet (P.w178482 : Set (v080436 (v973332 dep))) := P.w352401
  have w575652 : MeasurableSet (P.w207015 : Set (v080436 (v973332 dep))) := P.w450023
  have w646542 : MeasurableSet {ω : v080436 (v973332 dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have w597002 : MeasurableSet E := w844054.inter w646542
  have my := P.w880542 (B := v973332 dep)
  have w008352 : ∀ β', Measurable fun ω : v080436 (v973332 dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have w396022 : MeasurableSet w277572 :=
    w844054.inter (w750709 fun β' => (w008352 β').sub_const _ measurableSet_Icc)
  have w621811 : ∀ τ : v973332 dep → ℝ,
      MeasurableSet (P.w682062 ∩ {ω : v080436 (v973332 dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => w844054.inter (w750709 fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((w008352 β').sub_const _)) measurable_const)
  have w377402 : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have w282242 : P.w682062 ⊆ (P.w178482 : Set (v080436 (v973332 dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have w802460 : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.w872841 w597002 w579957 (LE.le.eventuallySubset (Set.inter_subset_left.trans w282242))
  set W := V.v945542 F
  set w117843 := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift w461455 := by
    refine (Sub.w316784 _ w674590).trans (S.Z.G.w712659 fun t ht => hf t a' ?_)
    linarith [(w794317 t ht).2]
  have w445303 : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine w416304 f w441061 fun i hi => ?_
    refine (Sub.w316784 _ w674590).trans ((w229621 S.Z.tow404550 β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        w614340 p t' β' = w614340 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.v796781 fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.w872841 (w621811 _) w597002
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, w478944.y] at h₁
    have h₂ := (w794317 t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have w900911 : S.X.v436134 P ≤ S.X.C.cell P.w207015ᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.w816944 _ _ w575652.compl w377402]
    refine S.X.C.w872841 (w579957.diff w844054) (w575652.compl.union w377402)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra w399353
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at w399353
    exact hω.2 ⟨w399353.1, fun β' => ⟨(hω.1 β').2, w399353.2 β'⟩⟩
  have keep : w461455 = w461455 ⊓ S.X.C.cell P.w207015 ⊔ w461455 ⊓ S.X.C.cell P.w207015ᶜ :=
    S.X.w402734 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (w750709 fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (w461455 ⊓ S.X.M P ⊔ S.X.v436134 P)
  have w187120 : Q ≤ S.X.M P := inf_le_left.trans w802460
  have w609964 : w553964 Q ≤ w553964 (S.X.C.cell E ⊓ w461455) + w553964 (S.X.C.cell T) :=
    w870226 (S.X.C.w966704 w575652) keep
      (S.X.C.w872841 w597002 w575652 (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left w900911)
  have w790473 : w553964 (S.X.C.cell T) = (w733344 (w957165 dep) (σ ^ 2)).real T := by
    rw [← w322504.w230914, S.X.C.w950659 T w377402, S.X.law]
  have w454247 : S.X.C.cell E ⊓ w461455 ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans w802460))))
      ((inf_le_inf_right _
        (S.X.C.w872841 w597002 w646542 (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have w683426 : w553964 W - w553964 (W ⊓ w117843) ≤ (w733344 (w957165 dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have w447747 : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf w445303 hWY
      rwa [← S.Z.L.w895121 w461455, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := w863387 W w117843
    have m₂ := w863387 (S.Z.L.lift Q) w117843
    have m₃ := w168669 (sup_le_sup_right w447747 w117843)
    have m₄ := w168669 (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ w117843)
    have w825593 := (len p (v973332 dep) (w957165 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G
      (w614340 p) S.Z.L Q (Q ⊓ Ξ) w187120).2 inf_le_left
    have w321962 := w168669 w454247
    linarith
  have w274230 : w553964 (w117843 ⊓ S.Z.G.v121055 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (w733344 (w957165 dep) (σ ^ 2)).real w277572 + 1 / (4 * σ) := by
    have w815617 : S.Z.G.v121055 H ≤ S.Z.L.lift (S.X.C.cell w277572) := by
      refine S.Z.G.v796781 fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.w872841
        (w621811 _) w396022 (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have w601332 : S.X.v436134 P ≤ S.X.C.cell w277572ᶜ :=
      S.X.C.w872841 (w579957.diff w844054) w396022.compl (LE.le.eventuallySubset fun ω hω w399353 => hω.2 w399353.1)
    set S₂ := S.X.C.cell w277572 ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.v436134 P) with hS₂
    have h₁ : w117843 ⊓ S.Z.G.v121055 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.w895121]
      exact le_inf (inf_le_right.trans w815617) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : w553964 S₂ ≤ w553964 (S.X.C.cell w277572 ⊓ Ξ) + w553964 (⊥ : S.Ω.Sub Unit) :=
      w870226 (S.X.C.w966704 w396022) (S.X.w990904 β _ w277572 w396022) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (w601332.trans (le_sup_right.trans le_sup_left)))
    rw [w629957, add_zero] at h₃
    have h₄ := S.X.tail β w277572 (a₀ + a') ((a - 1) * σ) w396022 (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨w073579, hy⟩ := hω
      have w928946 := hy β
      simp only [hβ, ↓reduceIte, sub_zero, w478944.y, Set.mem_Icc] at w928946
      have w573381 := (w073579.1 β).2
      simp only [w340883] at w573381
      have w513829 : (w957165 dep β : ℝ) = β.1.2 := rfl
      rw [w513829]
      have w632629 : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have w354342 : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [w354342] at h₄
    have h₅ := w168669 h₁
    have h₆ := w847496 (S₂ ⊓ S.X.v436134 P)
    have h₇ := w168669 (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := w168669 (inf_comm (S.X.C.cell w277572) Ξ ▸ le_rfl : S.X.C.cell w277572 ⊓ Ξ ≤ S.X.C.cell w277572 ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := w193360 (S.Z.G.v780494 H) W
  have e₂ := w193360 (S.Z.G.v780494 H) (W ⊓ w117843)
  have e₃ := w168669 (inf_le_inf_right (Sub.w884235 (S.Z.G.v780494 H) ⊥) (inf_le_left : W ⊓ w117843 ≤ W))
  have e₄ : (W ⊓ w117843).v945542 (S.Z.G.v780494 H) ≤ w117843 ⊓ S.Z.G.v121055 H :=
    le_inf ((Sub.w316784 _ inf_le_right).trans
      (w841902 (S.Z.L.w582376 _ (S.X.w990904 β _)) H)) (Sub.w316784 _ le_top)
  have e₅ := w168669 e₄
  have e₆ := w847496 (W ⊓ w117843 ⊓ Sub.w884235 (S.Z.G.v780494 H) ⊥)
  rw [step₁]
  linarith

end w439130.w873140
