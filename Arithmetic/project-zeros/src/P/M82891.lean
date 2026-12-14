module

public import P.M53687
public import P.M54296
public import P.M51577
public import P.M01626
public import P.M76368
public import P.M06724
public import P.M52545
public import P.M20557
public import P.M04096

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w834923

open w883580 w883580.Cone w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w153456

private theorem w775159 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono fun o ho => h o ho

private theorem w820180 {ι : Type} [Fintype ι] (A : ι → w131897 → Prop) :
    v780494 (fun o => ∃ i, A i o) ≤ ∑ i, v780494 (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold v780494
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem w475825 {Γ Δ : Type} (f : Γ → Δ) (Z : w131897 → Γ) : w704569 (fun o => f (Z o)) Z :=
  fun ω ω' h => by simp only [h]

private theorem w289821 {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ) : Function.Injective (w716979 e) := by
  rintro (a | a) (b | b) h <;> simp only [w716979, Sum.elim_inl, Sum.elim_inr, w561867.lo] at h
  · have := e.injective h; simp only [Sum.inl.injEq, Prod.mk.injEq] at this; rw [this.1]
  · exact absurd (e.injective h) (by simp)
  · exact absurd (e.injective h) (by simp)
  · have := e.injective h; simp only [Sum.inr.injEq] at this; rw [this]

private theorem w745615 {T : ℝ} (hT : 100 ≤ T) {k c : ℕ} (w860707 : k + 2 ≤ c) :
    2 * T * (T ^ c)⁻¹ ≤ (T ^ k)⁻¹ := by
  have w857782 : 1 ≤ T := by linarith
  have w056306 : 0 < T ^ c := by positivity
  have w616975 : 0 < T ^ k := by positivity
  have hk : T ^ k * T ^ 2 ≤ T ^ c := by rw [← pow_add]; exact pow_le_pow_right₀ w857782 w860707
  rw [← div_eq_mul_inv, div_le_iff₀ w056306]
  calc 2 * T ≤ T ^ 2 := by nlinarith
    _ = (T ^ k)⁻¹ * (T ^ k * T ^ 2) := by field_simp
    _ ≤ (T ^ k)⁻¹ * T ^ c := mul_le_mul_of_nonneg_left hk (by positivity)

private theorem w277087 {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] {w901829 : w131897 → ι → ZMod m} (w076789 : w369767 w901829) :
    w851296 W w901829 = w381257 Finset.univ fun x => w851296 W (fun o => w901829 o x) := by
  obtain ⟨hu, hI⟩ := (w834876 (E := fun x o => w901829 o x)).1 w076789
  have h := w231015 W hI fun x => (hu x).1
  simp only [w883580.w392675, Pi.one_apply, one_smul] at h
  exact h.symm

private theorem w039748 {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] [DecidableEq ι]
    {N' q : ι → ℕ} [∀ x, NeZero (N' x)] [∀ x, NeZero (q x)] {m : ℕ} [NeZero m]
    {w447730 : w131897 → ∀ x, ZMod (N' x)} {w865836 : w131897 → ∀ x, ZMod (q x)} (hU : w369767 (v908891 w447730 w865836))
    {w901829 : w131897 → ι → ZMod m} (w076789 : w369767 w901829) {τ : ℝ}
    (hE : ∀ x, v780494 (fun o => w901829 o x ≠ ((w865836 o x).val : ZMod m)) ≤ τ) (hm : ∀ x, m ≤ q x)
    (h₁ : ∑ x, (m : ℝ) / q x ≤ 1) (h₂ : ∑ x, (τ + (m : ℝ) / q x) ≤ 1) :
    ∃ w070244 : W.M.F, w406324 w070244 ∧ dist (w851296 W (v908891 w447730 w865836)) (w851296 W w901829 ⊞₂ w070244) ≤
      2 * w001460 (∑ x, (m : ℝ) / q x) (Real.log (Fintype.card (∀ x, ZMod (q x)))) +
      2 * w001460 (∑ x, (τ + (m : ℝ) / q x)) (Real.log (Fintype.card (ι → ZMod m))) := by
  obtain ⟨w336062, w955620, w892869⟩ := w250976.1 hU
  obtain ⟨w730869, Qh, w089491, w418712, w800729⟩ := w327327 (X := fun x o => w865836 o x) w955620 w336062.1 w892869.symm hm
  set F : w131897 → ι → ZMod m := fun o x => w730869 x o with w517647
  set w297251 : w131897 → ∀ x, Fin (q x / m) := fun o x => Qh x o with w502808
  let w770383 : (∀ x, ZMod m × Fin (q x / m)) ≃ (ι → ZMod m) × (∀ x, Fin (q x / m)) :=
    { toFun := fun f => (fun x => (f x).1, fun x => (f x).2)
      invFun := fun p x => (p.1 x, p.2 x)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w133356 : w369767 (v908891 F w297251) := w063112.w523873 w089491 w770383
  have w110546 := v265048.w029789 W w955620 w133356 w800729 h₁
  have w001002 : Indep w447730 (v908891 F w297251) :=
    w418712.symm.mono (w063112.w656511 w447730) (fun ω ω' h => congrArg (fun t => (t.2.1, t.2.2)) h)
  have w942765 : Indep F w297251 := (w250976.1 w133356).2.2
  have w591523 : Indep F (v908891 w447730 w297251) := (Indep.v084743 w001002 w942765).2
  have w073284 : Indep w447730 w297251 := w001002.mono (w063112.w656511 w447730) (w063112.w240671 F w297251)
  have w680632 : Loc (v908891 w447730 w297251) := (w250976.2 ⟨w336062, w063112.w949131 w133356, w073284⟩).1
  have e1 : w851296 W (v908891 w447730 w865836) = w851296 W w447730 ⊞₂ w851296 W w865836 := (w878789 (W := W) w892869).1
  have e2 : w851296 W w447730 ⊞₂ w851296 W (v908891 F w297251) = w851296 W F ⊞₂ w851296 W (v908891 w447730 w297251) := by
    rw [← (w878789 (W := W) w001002).1, ← (w878789 (W := W) w591523).1]
    exact w715882 (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
      (fun ω ω' h => congrArg (fun t => (t.2.1, (t.1, t.2.2))) h)
  have hFE : v780494 (fun o => F o ≠ w901829 o) ≤ ∑ x, (τ + (m : ℝ) / q x) := by
    refine (w775159 fun o ho => Function.ne_iff.1 ho).trans ((w820180 _).trans
      (Finset.sum_le_sum fun x _ => ?_))
    have a := v265048.w552676 (fun o => F o x) (fun o => ((w865836 o x).val : ZMod m)) (fun o => w901829 o x)
    have b : v780494 (fun o => F o x ≠ ((w865836 o x).val : ZMod m)) ≤ (m : ℝ) / q x :=
      v265048.w886669 (Z := w865836) (F := F) (Q := w297251) w800729 x
    have c := hE x
    linarith
  have hr : ∀ Y : w131897 → ι → ZMod m, (Set.range Y).ncard ≤ Fintype.card (ι → ZMod m) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have w551961 : 0 ≤ ∑ x, (τ + (m : ℝ) / q x) := le_trans (w063112.w814336 _) hFE
  have w469865 := w301022 W (w063112.w812984 w133356).1 w076789.1 (hr F) (hr w901829) w551961 h₂ hFE
  refine ⟨w851296 W (v908891 w447730 w297251), v050344.w982659 (w866599 (W := W) w680632) w680632, ?_⟩
  calc dist (w851296 W (v908891 w447730 w865836)) (w851296 W w901829 ⊞₂ w851296 W (v908891 w447730 w297251))
      ≤ dist (w851296 W (v908891 w447730 w865836)) (w851296 W w447730 ⊞₂ w851296 W (v908891 F w297251)) +
        dist (w851296 W w447730 ⊞₂ w851296 W (v908891 F w297251)) (w851296 W w901829 ⊞₂ w851296 W (v908891 w447730 w297251)) := dist_triangle _ _ _
    _ ≤ (dist (w851296 W w447730) (w851296 W w447730) + dist (w851296 W w865836) (w851296 W (v908891 F w297251))) +
        (dist (w851296 W F) (w851296 W w901829) + dist (w851296 W (v908891 w447730 w297251)) (w851296 W (v908891 w447730 w297251))) := by
        refine add_le_add ?_ ?_
        · rw [e1]; exact w933315 _ _ _ _
        · rw [e2]; exact w933315 _ _ _ _
    _ ≤ _ := by simp only [dist_self, zero_add, add_zero]; exact add_le_add w110546 w469865

open Classical in
theorem w003860 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ fun P => ∀ (w134757 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => w961946 (B' o) (Z o) α) →
          ∃ w070244 : (w.core P).W'.M.F, w406324 w070244 ∧
            dist (w.A.w420401 P (w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B')))
              ((w.core P).v133105 (w381257 Finset.univ (Sum.elim
                (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ w070244)) ≤
              (sc.T ^ c₁)⁻¹ := by
  refine ⟨19 * (c₁ + 1) + 2, ?_⟩
  intro c hc w sc g w080981 w465659 Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hcs B' Z hU
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hinj := w289821 e
  set w144611 : w131897 → Box Q := fun o => w961946 (B' o) (Z o) with w500740
  let eqv : (Box Q × Box N) ≃ (Box Q × Box N) :=
    { toFun := fun V => (w961946 V.1 V.2, V.2)
      invFun := fun V => (fun α => V.1 α - ((V.2 α).val : ZMod (Q α)), V.2)
      left_inv := fun V => Prod.ext (funext fun α => by simp [w961946]) rfl
      right_inv := fun V => Prod.ext (funext fun α => by simp [w961946]) rfl }
  have w315701 : w369767 (v908891 w144611 Z) := w063112.w523873 hU eqv
  obtain ⟨-, w336062, w987637⟩ := w250976.1 hU
  obtain ⟨w955620, -, w182151⟩ := w250976.1 w315701
  have w718250 : w369767 (w201639 e Z) := v493898.w982486.w856889 N (w716979 e) hinj (fun β o => Z o β) w336062
  have w222776 : w369767 (w201639 e w144611) := v493898.w982486.w856889 Q (w716979 e) hinj (fun β o => w144611 o β) w955620
  have w642021 : Indep (w201639 e Z) (w201639 e B') :=
    w987637.symm.mono (fun ω ω' h => congrArg (fun z x => z (w716979 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (w716979 e x)) h)
  have w146477 : Indep (w201639 e Z) (w201639 e w144611) :=
    w182151.symm.mono (fun ω ω' h => congrArg (fun z x => z (w716979 e x)) h)
      (fun ω ω' h => congrArg (fun z x => z (w716979 e x)) h)
  have w723382 : w369767 (v908891 (w201639 e Z) (w201639 e w144611)) := w250976.2 ⟨w718250, w222776, w146477⟩
  have w886878 : w851296 w.A.tow058570 (w201639 e Z) ⊞₂ w851296 w.A.tow058570 (w201639 e B') =
      w851296 w.A.tow058570 (v908891 (w201639 e Z) (w201639 e w144611)) := by
    rw [← (w878789 (W := w.A.tow058570) w642021).1]
    refine w715882 ?_ ?_
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [w201639, w500740, w961946] at e1 e2 ⊢
      rw [e1] at e2
      exact add_right_cancel e2
    · intro ω ω' h
      simp only [v908891, Prod.mk.injEq] at h ⊢
      refine ⟨h.1, funext fun x => ?_⟩
      have e1 := congrFun h.1 x
      have e2 := congrFun h.2 x
      simp only [w201639, w500740, w961946] at e1 e2 ⊢
      rw [e1, e2]
  have w220706 : (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Pl ⊕ w776805) ≤ Fintype.card σ := Fintype.card_le_of_injective _ hinj
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := hcs.card_le
    have h3 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Fintype.card (Pl ⊕ w776805) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h1
      _ ≤ sc.T := h2.trans h3
  have w242877 : sc.τ ≤ (sc.T ^ c)⁻¹ := by
    have he0 := sc.w126749
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]; linarith [sc.w174030, (div_le_one w404670).mpr (show (1 : ℝ) ≤ sc.T from w857782)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.w840497, w080981.1.1]
  have w813904 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) w080981.2.2.2.1
    exact pow_le_pow_left₀ w404670.le (by nlinarith) c
  have w531659 := w745615 hT (show 19 * (c₁ + 1) + 2 ≤ c by omega)
  have w347298 : (sc.T ^ (19 * (c₁ + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have w387418 : 0 ≤ (sc.T ^ c)⁻¹ := by positivity
  refine v052466.w953472.mono sc.ω (v052466.w064037 sc.ω fun P hP => hP) (by positivity) fun P hP _ => ?_
  intro w134757 _ E hE
  have w572634 := sc.w694196 P hP
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.pos
  have w515559 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0.le w572634.2 _
  have w710219 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (sc.T ^ c)⁻¹ * Q α := by
    intro α
    have hQ := hcs.w311812 α
    calc (((P : ℕ) ^ sc.n : ℕ) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n := by push_cast; ring
      _ ≤ sc.Y ^ sc.n := w515559
      _ = (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * sc.T ^ c) := by field_simp
      _ ≤ (sc.T ^ c)⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ c) := by
          have : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) w515559
          gcongr
      _ ≤ (sc.T ^ c)⁻¹ * Q α := by gcongr
  have w125084 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ (sc.T ^ c)⁻¹ := fun α => by
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α)))]
    exact w710219 α
  have w542088 : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
    have w307765 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Q α := by nlinarith [w710219 α]
    exact_mod_cast h2
  have w703883 : ∑ x : Pl ⊕ w776805, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (w716979 e x) ≤ sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ w776805, (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => w125084 _
      _ = Fintype.card (Pl ⊕ w776805) * (sc.T ^ c)⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right w220706 w387418
  have w182475 : ∑ x : Pl ⊕ w776805, (sc.τ + (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q (w716979 e x)) ≤
      2 * sc.T * (sc.T ^ c)⁻¹ := by
    calc _ ≤ ∑ _x : Pl ⊕ w776805, 2 * (sc.T ^ c)⁻¹ := Finset.sum_le_sum fun x _ => by linarith [w125084 (w716979 e x)]
      _ = Fintype.card (Pl ⊕ w776805) * (2 * (sc.T ^ c)⁻¹) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (2 * (sc.T ^ c)⁻¹) := mul_le_mul_of_nonneg_right w220706 (by positivity)
      _ = 2 * sc.T * (sc.T ^ c)⁻¹ := by ring
  have hs1 : sc.T * (sc.T ^ c)⁻¹ ≤ 2 * sc.T * (sc.T ^ c)⁻¹ := by nlinarith
  have w904687 := (w834876.1 hE.1).1
  have w076789 : w369767 (fun o x => E (w716979 e x) o) :=
    v493898.w982486.w856889 (fun _ => (P : ℕ) ^ sc.n) (w716979 e) hinj E hE.1
  have w169809 : ∀ x, v780494 (fun o => (fun o x => E (w716979 e x) o) o x ≠
      ((w201639 e w144611 o x).val : ZMod ((P : ℕ) ^ sc.n))) ≤ sc.τ := by
    intro x
    refine le_trans (w775159 ?_) (hE.2 (w716979 e x))
    intro o ho he
    apply ho
    show E (w716979 e x) o = _
    rw [he]
    exact Int.cast_natCast _
  obtain ⟨w070244, w429416, hdist⟩ := w039748 (w.core P).W' w723382 w076789 w169809 (fun x => w542088 _)
    (w703883.trans (hs1.trans (w531659.trans w347298))) (w182475.trans (w531659.trans w347298))
  refine ⟨w070244, w429416, ?_⟩
  rw [w886878, w883580.w101841.w691970 w P w723382.1, ← (w.core P).w740514 w723382.1, (w.core P).w188693.dist_eq]
  have w046396 : w381257 Finset.univ (Sum.elim
      (fun π => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e.lo π)))
      (fun i => w255659 (w.sys P w134757) sc.n (w398937 sc.n fun _ => 1) (E (e (Sum.inr i))))) =
      w851296 (w.core P).W' (fun o x => E (w716979 e x) o) := by
    rw [w277087 _ w076789]
    congr 1
    funext x
    rcases x with π | i
    · simp only [Sum.elim_inl]
      rw [← w883580.w871671.w667908 (w.sys P w134757) w.w012600 (w904687 (e.lo π)) 1, one_smul]; rfl
    · simp only [Sum.elim_inr]
      rw [← w883580.w871671.w667908 (w.sys P w134757) w.w012600 (w904687 (e (Sum.inr i))) 1, one_smul]; rfl
  rw [w046396]
  refine hdist.trans ?_
  have w088852 : (100 : ℝ) ≤ sc.T ^ (c₁ + 1) := le_trans hT (le_self_pow₀ w857782 (by omega))
  have hTS : sc.T ≤ sc.T ^ (c₁ + 1) := le_self_pow₀ w857782 (by omega)
  have hS0 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have w988464 : (sc.T ^ (c₁ + 1))⁻¹ ^ 19 = (sc.T ^ (19 * (c₁ + 1)))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have w944431 : sc.T ^ 2 ≤ (sc.T ^ (c₁ + 1)) ^ 2 := pow_le_pow_left₀ w404670.le hTS 2
  have w420040 := (v265048.w087676 w222776 w404670.le (fun x => (hcs.w328857 _).trans (by linarith)) w220706).2
  have w496657 : Real.log ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w572634.2) (Nat.cast_nonneg _)) sc.w746105
  have w004599 := (v265048.w087676 (q := fun _ : Pl ⊕ w776805 => (P : ℕ) ^ sc.n) w076789 w404670.le (fun _ => w496657) w220706).2
  have w578897 := v265048.w802669 w088852 (Finset.sum_nonneg fun x _ => by positivity)
    (w703883.trans (hs1.trans (w531659.trans w988464.symm.le))) (Real.log_natCast_nonneg _) (w420040.trans w944431)
  have w053627 := v265048.w802669 w088852 (Finset.sum_nonneg fun x _ => by have := sc.w282656; positivity)
    (w182475.trans (w531659.trans w988464.symm.le)) (Real.log_natCast_nonneg _) (w004599.trans w944431)
  have w691372 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ / 100 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) (by positivity)
  have w214926 : (sc.T ^ (c₁ + 1))⁻¹ ^ 6 ≤ (sc.T ^ (c₁ + 1))⁻¹ :=
    pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hc0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  calc _ ≤ (sc.T ^ (c₁ + 1))⁻¹ ^ 6 + (sc.T ^ (c₁ + 1))⁻¹ ^ 6 := add_le_add w578897 w053627
    _ ≤ (sc.T ^ c₁)⁻¹ := by linarith

end w920300.v307400.w834923
