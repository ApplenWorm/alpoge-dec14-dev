module

public import P.M14304

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w243668
open v746865
variable {A : v746865} {σ : w584766}

theorem w709891 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (l.m J)) (Nat.cast_nonneg (l'.m J)) 3
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  norm_num at this
  linarith

theorem w457994 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.v543941] with J h h' pos k i
  cases i with
  | inl i => exact (h k i).trans (by gcongr; exact le_max_left _ _)
  | inr i => exact (h' k i).trans (by gcongr; exact le_max_right _ _)

theorem w655877 (l l' : w243668 A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    w027489 (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  refine l'.norm.imp fun c hc => hc.mono fun J h k i => ?_
  cases i with
  | inl i => simpa using (Real.exp_pos _).le
  | inr i => exact h k i

def v678372 (l l' : w243668 A σ) : w243668 A σ :=
  v376620 (fun J => w550236 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => w999643 (l.word J) (l'.word J)) (w709891 l l') (w457994 l l')

def w609632 (l l' : w243668 A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  w550236 (l.S J) (l'.S J) ⊓ v747052.Sub.v663963 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem w263072 {l l' : w243668 A σ} {J : ℕ} {x} : x ∈ (w609632 l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      w357961.v089970 A.M.W (l.t J) (x ∘ .inl) + w357961.v089970 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [w609632, v747052.Sub.v695908, v747052.Sub.v205885, v747052.Sub.v860310, w015096]
  rfl

theorem w110062 (l l' : w243668 A σ) (J : ℕ) : A.v968609 (w609632 l l' J) :=
  w067405 (w999643 (l.word J) (l'.word J)) (w258868 _ w870049)

def v551651 (l l' : w243668 A σ) : w243668 A σ :=
  v376620 (w609632 l l') (fun J => Matrix.fromCols 0 (l'.t J)) (w110062 l l') (w709891 l l') (w655877 l l')

theorem w611988 (l l' : w243668 A σ) : l ≤ v678372 l l' :=
  w744365.2 ⟨_, (w315006 fun _ => id).v325429 v281080, .of_forall fun J x hx => by
    rw [w668979, w491894, w237600, w015096]
    exact ⟨⟨hx, (l'.S J).1.zero_mem⟩, by simp [← Pi.zero_def]⟩⟩

theorem w668548 (l l' : w243668 A σ) : l' ≤ v678372 l l' :=
  w744365.2 ⟨_, v281080.v325429 (w315006 fun _ => id), .of_forall fun J x hx => by
    rw [w668979, w491894, w237600, w015096]
    exact ⟨⟨(l.S J).1.zero_mem, hx⟩, by simp [← Pi.zero_def]⟩⟩

theorem w585488 (l l' : w243668 A σ) : v551651 l l' ≤ l :=
  w397705.2 ⟨_, (w315006 fun _ => .inl).v480196, .of_forall fun J x hx => by
    rw [w680580, w491894, w015096, w237600, zero_add, map_neg]
    exact ⟨(l.S J).1.neg_mem (w263072.1 hx).1.1, eq_neg_of_add_eq_zero_right (w263072.1 hx).2⟩⟩

theorem w667962 (l l' : w243668 A σ) : v551651 l l' ≤ l' :=
  w397705.2 ⟨_, w315006 fun _ => .inr, .of_forall fun J x hx => by
    rw [w491894, w015096, w237600, zero_add]
    exact ⟨(w263072.1 hx).1.2, rfl⟩⟩

theorem w909248.mono {l l' : w243668 A σ} (h : l.w909248) (le : l ≤ l') : l'.w909248 :=
  h.imp fun _ hφ => hφ.trans le

theorem w685155 : (o : w243668 A σ).w909248 := ⟨0, by rw [neg_zero]; exact w842307 o⟩

theorem w799463 (l : w243668 A σ) {ϑ w769879 : ℝ} (h : ϑ ≤ w769879) : v156606 ϑ l ≤ v156606 w769879 l :=
  (w836975 (w769879 - ϑ) (sub_nonneg.2 h) _).trans (by simpa using (w806064 ϑ (w769879 - ϑ) l).1)

theorem w909248.v551651 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) : (v551651 l l').w909248 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, e⟩ := v940827.1 ((w799463 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', e'⟩ := v940827.1 ((w799463 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', w187835.2 ⟨_, hg.v480196.v325429 hg', ?_⟩⟩
  filter_upwards [e, e'] with J e e' x hx
  rw [w668979, w680580, w263072, w015096, w237600, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
    map_neg, ← (e x hx).2, ← (e' x hx).2]
  exact ⟨⟨⟨(l.S J).1.neg_mem (e x hx).1, (e' x hx).1⟩, neg_add_cancel _⟩, (e' x hx).2⟩

theorem w701943 (d : v622112 A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.v968609 S) (hS' : A.v968609 S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.w921249 S t + d.w921249 S' t' - d.w921249 (w550236 S S') (Matrix.fromCols t t') := by
  classical
  set K : A.M.Sub (ι ⊕ ι') := w550236 S S' ⊓ v747052.Sub.v663963 (Matrix.fromCols t t') ⊥ with hK
  set pr : Matrix ι' (ι ⊕ ι') ℚ := Matrix.fromCols 0 1 with hpr
  have w196064 : ∀ x, w357961.v089970 A.M.W pr x = fun k => x (.inr k) := fun x => by
    rw [w015096, w237600, v834731, zero_add]
  have wK : A.v968609 K := w067405 (w999643 hS hS') (w258868 _ w870049)
  have mul : t' * pr = Matrix.fromCols 0 t' := by simp [hpr, Matrix.mul_fromCols]
  have w069986 : (K.map pr : A.M.Sub ι') = S' := by
    refine v747052.Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun hy => ?_⟩
    · rw [← e, w196064]
      exact hx.1.2
    · obtain ⟨x, hx, e⟩ : -w357961.v089970 A.M.W t' y ∈ (S.map t).1 := ht ▸ v747052.Sub.v900321 _
      refine ⟨Sum.elim x y, ⟨⟨hx, hy⟩, v747052.Sub.v205885.2 (v747052.Sub.v860310.2 ?_)⟩, w196064 _⟩
      rw [w015096]
      exact add_eq_zero_iff_eq_neg.2 e
  have ker : K ⊓ v747052.Sub.v663963 (t' * pr) ⊥ = w550236 (S ⊓ v747052.Sub.v663963 t ⊥) (S' ⊓ v747052.Sub.v663963 t' ⊥) := by
    refine v747052.Sub.ext fun x => ?_
    simp only [hK, v747052.Sub.v695908, v747052.Sub.w509559, v747052.Sub.v205885, v747052.Sub.v860310, w015096, w963817, w196064]
    exact ⟨fun ⟨⟨h, e⟩, e'⟩ => ⟨⟨h.1, by simpa [e'] using e⟩, h.2, e'⟩,
      fun ⟨h, h'⟩ => ⟨⟨⟨h.1, h'.1⟩, by rw [h.2, h'.2, add_zero]⟩, h'.2⟩⟩
  have zero : ∀ {X : A.M.Sub ι} {X' : A.M.Sub ι'}, A.v968609 X → A.v968609 X' → d.w921249 (w550236 X X') pr = 0 := by
    intro X X' hX hX'
    have := d.w367085 hX hX' (0 : Matrix Unit ι ℚ) 0 (by simp)
    rw [Matrix.fromCols_zero, d.w384732 hX (by simp), d.w384732 (w999643 hX hX') (by simp),
      v747052.Sub.v306500, inf_top_eq] at this
    linarith
  have h₁ := d.w367085 hS hS' t t' (ht ▸ le_top)
  have h₂ := d.w912273 wK t' pr
  rw [ker, zero (w067405 hS (w258868 _ w870049)) (w067405 hS' (w258868 _ w870049)), w069986, mul] at h₂
  linarith

variable {d : v622112 A} (R : (v956908 d σ).Real)

theorem w273717 (l l' : w243668 A σ) : R.U (v678372 l l') = R.U l ⊔ R.U l' := by
  have le : R.U l ⊔ R.U l' ≤ R.U (v678372 l l') := sup_le (R.mono (w611988 l l')) (R.mono (w668548 l l'))
  have mem := (R.C.C Unit).supClosed (R.mem l) (R.mem l')
  refine le_antisymm (v556251.w733473 (R.mem _) mem fun φ => ?_) le
  refine le_sup_left.trans (ge_of_eq (b := R.C.w247121 φ (R.U (v678372 l l'))) ?_)
  have w907786 : _ = R.C.tow738040.w907786 (R.C.w247121 φ (R.U (v678372 l l'))) :=
    tendsto_nhds_unique (w593141 R φ l l') (w442988 R φ)
  exact congrArg Subtype.val (w919496.w088851 (L := R.C.L Unit)
    (a := ⟨_, R.C.w830435 φ _ mem⟩) (b := ⟨_, R.C.w830435 φ _ (R.mem _)⟩) (sup_le_sup_right le _) w907786.ge)

theorem w834383 {l l' : w243668 A σ} (h : l.w909248) (h' : l'.w909248) : R.U (v551651 l l') = R.U l ⊓ R.U l' := by
  have le : R.U (v551651 l l') ≤ R.U l ⊓ R.U l' := le_inf (R.mono (w585488 l l')) (R.mono (w667962 l l'))
  obtain ⟨mem, -, lim⟩ := h.U R
  obtain ⟨mem', -, lim'⟩ := h'.U R
  obtain ⟨-, -, w989098⟩ := (h.mono (w611988 l l')).U R
  obtain ⟨w767128, -, w676553⟩ := (h.v551651 h').U R
  have w907786 := tendsto_nhds_unique w676553 (((lim.add lim').sub w989098).congr' ?_)
  · have w391512 := w738040.w384816 (⟨_, mem⟩ : R.C.L Unit) ⟨_, mem'⟩
    rw [w273717] at w907786
    refine congrArg Subtype.val (w919496.w088851 (L := R.C.L Unit)
      (a := ⟨_, w767128⟩) (b := ⟨_, mem⟩ ⊓ ⟨_, mem'⟩) le ?_)
    exact (eq_sub_of_add_eq' w391512).le.trans w907786.ge
  · filter_upwards [h.w812854] with J w513829
    rw [v551651, v678372, w232475, w232475, w609632, w701943 d (l.word J) (l'.word J) _ w513829, sub_div, add_div]

theorem w601800 (g : ℕ → w354531 v642603) {l l' : w243668 A σ} (h : l ≤ l') : v481252 g l ≤ v481252 g l' := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, hk, e.mono fun J w513829 => ⟨?_, ?_⟩⟩
  · exact ((A.act.hom (g J)).w169061 _ _).ge.trans ((A.act.hom (g J)).mono w513829.1)
  · refine ((A.act.hom (g J)).mono w513829.2).trans_eq ?_
    rw [v747052.Hom.w884161, v747052.Hom.w696044]
    rfl

theorem w161049 (g : ℕ → w354531 v642603) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.v968609 (S J)) :
    (v481252 g (v121055 S h) : w243668 A σ) = v121055 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => w450670 _ (h J) := by
  simp only [v481252, v121055, v376620]
  congr
  exact funext fun J => (A.act.hom (g J)).w169061 _ _

theorem w408598 (g : ℕ → w354531 v642603) : (v481252 g o : w243668 A σ) = o := by
  rw [o, w161049]
  simp only [v747052.Hom.w922136]

end w243668
end w357961
