import Mathlib
import P.M78787

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K.w801682

open Metric Set Module w273655 w852649 w766571 w615339 w920401

theorem w149998 {X I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {C : w151962 X} {b : ℕ → ℕ} (hC : v374654 C) (h : w763517 C b) (g : I → X → ℝ) (hg : ∀ i, w704041 C 2 (g i))
    (h0 : ∀ i, ∀ x ∈ C.U, g i x ≠ 0) (T : Finset I) :
    v374654 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ ∧
      w763517 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ (fun M => b (M + 5 * T.card)) := by
  classical
  have hS : ∀ T : Finset I, v374654 ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩ := fun T =>
    ⟨hC.1, by
      rintro f (hf | ⟨i, -, rfl⟩)
      · exact hC.2 f hf
      · exact (w392932 hC (hg i)).inv (h0 i)⟩
  refine ⟨hS T, ?_⟩
  induction T using Finset.induction_on with
  | empty => exact w306694 (C := C) rfl (by rintro f (hf | ⟨i, hi, -⟩); exacts [hf, by simp at hi]) h
  | insert a T ha ih =>
    have := w010397 (hS T) (w732845 (C := C) (C' := ⟨C.U, C.G ∪ {f | ∃ i ∈ T, f = fun x => (g i x)⁻¹}⟩)
      (fun _ hx => hx) (fun _ hf => Or.inl hf) (hg a)) ih
    refine w431480 (b := fun M => b (M + 2 + 3 + 5 * T.card))
      (fun M => le_of_eq (by rw [Finset.card_insert_of_notMem ha]; congr 1; ring)) (w306694 ?_ ?_ this)
    · ext x
      exact ⟨fun hx => ⟨hx, h0 a x hx⟩, fun hx => hx.1⟩
    · rintro f (hf | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl hf)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)

variable {ι : Type}

def w764856 (L : List (w523590 ι)) : w151962 (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem w918160 (L : List (w523590 ι)) : (1 : w523590 ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem w555204 (L : List (w523590 ι)) {d e : ℕ} (h : d ≤ e) {f : w523590 ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (w918160 L)

theorem w111675 {L : List (w523590 ι)} {d : ℕ} {f : w523590 ι} (h : w704041 (w764856 L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact w555204 L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem w254490 {L : List (w523590 ι)} (d : ℕ) : ∀ f ∈ W L ^ d, w704041 (w764856 L) d f := by
  have h1 : ∀ f ∈ W L, w704041 (w764856 L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact w938940 a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

theorem w790911 {ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : w391663 e₁ e₂ x n ∈ w099071.v017302 :=
  lt_trans (by norm_num) (w074565 _ _).2

def w794411 {ν : Type} (e₁ e₂ : ν → ι) (L : List (w523590 ι)) : Prop :=
  ∀ φ, φ ∈ L ↔ ∃ n, ∃ h ∈ w476069, φ = fun x => h (w391663 e₁ e₂ x n)

theorem w250075 {ν : Type} {e₁ e₂ : ν → ι} {L : List (w523590 ι)} (hL : w794411 e₁ e₂ L) (n : ν) {d : ℕ} {f : ℂ → ℝ}
    (h : w704041 v634011 d f) : w704041 (w764856 L) d (fun x => f (w391663 e₁ e₂ x n)) :=
  w185978 (C := v634011) (D := w764856 L) (fun x => w391663 e₁ e₂ x n) (fun x _ => w790911 e₁ e₂ x n)
    (fun g hg => Or.inr ((hL _).2 ⟨n, g, hg, rfl⟩)) h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem w517058 {ν : Type} (e₁ e₂ : ν → ι) (n : ν) (k : ℕ) : ContDiff ℝ k (fun x => w391663 e₁ e₂ x n) :=
  (w530443 k).comp (f := fun x : ι → ℝ => (x (e₁ n), x (e₂ n))) (by fun_prop)

omit [DecidableEq ι] in
theorem w942729 (w271445 : w847787) {ν : Type} {e₁ e₂ : ν → ι} {L : List (w523590 ι)} (hL : w794411 e₁ e₂ L) {φ : w523590 ι}
    (hφ : φ ∈ L) (k : ℕ) : ContDiff ℝ k φ := by
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  exact (w258261 w271445 hh k).comp_contDiff (w517058 e₁ e₂ n k) fun x => w790911 e₁ e₂ x n

theorem w853816 (w271445 : w847787) {ν : Type} {e₁ e₂ : ν → ι} {L : List (w523590 ι)} (hL : w794411 e₁ e₂ L) {S : ℕ}
    (hS : 16 ≤ S) : w451596 S L := by
  intro φ hφ
  refine ⟨w942729 w271445 hL hφ, fun j => ?_⟩
  obtain ⟨n, h, hh, rfl⟩ := (hL φ).1 hφ
  have w087246 : w704041 v634011 2 (fun z => 1 + (-1) * (z.re * z.re)) :=
    w325739 (.mono (by omega) (.const 1)) (.mul pre pre) _
  refine w555204 L (d := 8) (by omega) (w111675 (.congr (fun x _ => ?_) (w250075 hL n (.add
    (w938940 (.mul (.mul (.mul w087246 w087246) w936609) (w757802 w271445 hh 1)) ((Pi.single j 1 : ι → ℝ) (e₁ n)))
    (w938940 (.mono (by omega) (.mul (.mul (.mul w634074 w634074) w669397) (w757802 w271445 hh Complex.I)))
      ((Pi.single j 1 : ι → ℝ) (e₂ n)))))))
  have d1 := Complex.ofRealCLM.hasFDerivAt.comp x ((w548048 (x (e₁ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₁ n) x))
  have d2 := Complex.ofRealCLM.hasFDerivAt.comp x ((w392643 (x (e₂ n))).2.2.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (e₂ n) x))
  have d3 : HasFDerivAt (fun x => w391663 e₁ e₂ x n) _ x := d1.add ((d2.const_add (3 / 4)).mul_const Complex.I)
  have w485701 := ((((w258261 w271445 hh 1).differentiableOn (by simp)).differentiableAt
    (w755986.mem_nhds (w790911 e₁ e₂ x n))).hasFDerivAt.comp x d3).fderiv
  show fderiv ℝ (h ∘ fun x => w391663 e₁ e₂ x n) x _ = _
  rw [w485701]
  have lin : ∀ (l : ℂ →L[ℝ] ℝ) (a b : ℝ), l ((a : ℂ) + Complex.I * b) = a * l 1 + b * l Complex.I := by
    intro l a b
    rw [show (a : ℂ) + Complex.I * b = a • (1 : ℂ) + b • Complex.I by simp [mul_comm], map_add,
      map_smul, map_smul]; rfl
  refine (lin _ (_ * (Pi.single j 1 : ι → ℝ) (e₁ n)) (_ * (Pi.single j 1 : ι → ℝ) (e₂ n))).trans ?_
  have r1 : (w391663 e₁ e₂ x n).re = w124289 (x (e₁ n)) := w063585 _ _
  have r2 : (w391663 e₁ e₂ x n).im - 3 / 4 = w915658 (x (e₂ n)) := by rw [w391663, w918685]; ring
  simp only [v154339, v273172, r1, r2]
  ring

theorem w284523 (k x : ℕ) : w920401.w731930 k x = w160848.w731930 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [w160848.w835149, ← ih]; rfl

theorem w361913 (w271445 : w847787) (w513829 : w740711) {ν : Type} [Fintype ν] {e₁ e₂ : ν → ι} {L : List (w523590 ι)}
    (he : Function.Injective (Sum.elim e₁ e₂)) (hL : w794411 e₁ e₂ L) {S : ℕ} (hS : 16 ≤ S)
    (hι : Fintype.card ι ≤ S) : w830823 (w764856 L) S (w160848.w731930 8 S) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ν
  let κ := {i // ¬ i ∈ range (Sum.elim e₁ e₂)}
  have hc : Fintype.card ι = N * 2 + Fintype.card κ := by
    have a1 := Fintype.card_subtype_compl (fun i => i ∈ range (Sum.elim e₁ e₂))
    have a2 := Set.card_range_of_injective he
    have a3 := Fintype.card_subtype_le (fun i => i ∈ range (Sum.elim e₁ e₂))
    rw [Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin] at a2
    have w560602 : Fintype.card {i // i ∈ range (Sum.elim e₁ e₂)} = N + N := by convert a2
    have w531508 : Fintype.card κ = Fintype.card ι - (N + N) := by rw [← w560602]; convert a1
    omega
  have hfr : finrank ℝ (Fin N → ℂ) = N * 2 := by rw [Module.finrank_pi_fintype]; simp
  have hgen : ∀ m, ∀ f ∈ w326116, (fun z : Fin N → ℂ => (f (z m)).re) ∈ (w631781 N).G ∧
      (fun z : Fin N → ℂ => (f (z m)).im) ∈ (w631781 N).G := fun m f hf =>
    ⟨⟨m, f, w363085.1 hf, Or.inl rfl⟩, ⟨m, f, w363085.1 hf, Or.inr rfl⟩⟩
  have w337794 : v374654 (w631781 N) := by
    refine ⟨?_, ?_⟩
    · show IsOpen {z : Fin N → ℂ | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im}
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt (f := fun z : Fin N → ℂ => |(z i).re|) (by fun_prop) continuous_const).inter
          (isOpen_lt (g := fun z : Fin N → ℂ => (z i).im) continuous_const (by fun_prop))
    · rintro h ⟨i, f, hf, hh⟩
      have : ContDiffOn ℝ 1 (fun z : Fin N → ℂ => f (z i)) (w631781 N).U :=
        (w274395 w271445 (w363085.2 hf) 1).comp (contDiff_apply ℝ ℂ i).contDiffOn
          fun z hz => lt_trans (by norm_num) (hz i).2
      rcases hh with rfl | rfl
      · exact Complex.reCLM.contDiff.comp_contDiffOn this
      · exact Complex.imCLM.contDiff.comp_contDiffOn this
  have w917840 : ∀ m, w704041 (w631781 N) 1 (fun z => (z m).re) := fun m => .gen (hgen m id (w363085.2 (Or.inl rfl))).1
  have w828903 : ∀ m, w704041 (w631781 N) 1 (fun z => (z m).im - 3 / 4) := fun m =>
    .congr (fun z _ => sub_eq_add_neg _ _) (.add (.gen (hgen m id (w363085.2 (Or.inl rfl))).2)
      (.mono (by omega) (.const (-(3 / 4)))))
  have c1 : w704041 (w631781 N) 2 (fun _ => (1 : ℝ)) := .mono (by omega) (.const 1)
  let g : Fin N × Fin 4 → (Fin N → ℂ) → ℝ := fun i z =>
    ![1 - (z i.1).re * (z i.1).re, (z i.1).im - 3 / 4, 1 + (z i.1).re * (z i.1).re,
      1 + ((z i.1).im - 3 / 4) * ((z i.1).im - 3 / 4)] i.2
  obtain ⟨hS2, hK2⟩ := w149998 w337794 (w513829 N) g (by
      rintro ⟨m, k⟩
      fin_cases k
      · exact .congr (fun z _ => by simp [g, sub_eq_add_neg]) (w325739 c1 (.mul (w917840 m) (w917840 m)) (-1))
      · exact .mono (by omega) (w828903 m)
      · exact .add c1 (.mul (w917840 m) (w917840 m))
      · exact .add c1 (.mul (w828903 m) (w828903 m)))
    (by
      rintro ⟨m, k⟩ z hz
      have a1 := (sq_lt_one_iff_abs_lt_one _).2 (hz m).1
      have a2 := (hz m).2
      fin_cases k
      · show 1 - (z m).re * (z m).re ≠ 0; nlinarith
      · show (z m).im - 3 / 4 ≠ 0; linarith
      · show 1 + (z m).re * (z m).re ≠ 0; nlinarith [mul_self_nonneg (z m).re]
      · show 1 + ((z m).im - 3 / 4) * ((z m).im - 3 / 4) ≠ 0; nlinarith) Finset.univ
  set w171972 : w151962 (Fin N → ℂ) := ⟨(w631781 N).U, (w631781 N).G ∪ {f | ∃ i ∈ Finset.univ, f = fun x => (g i x)⁻¹}⟩
  have w780697 : ∀ {d f}, w704041 (w631781 N) d f → w704041 w171972 d f := fun h =>
    w732845 (C := w631781 N) (C' := w171972) (fun _ hx => hx) (fun _ hf => Or.inl hf) h
  have gi : ∀ i, w704041 w171972 1 (fun z => (g i z)⁻¹) := fun i => .gen (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ : (ι → ℝ) → (Fin N → ℂ) × (κ → ℝ) := fun x => (fun m => w391663 e₁ e₂ x (e.symm m), fun i => x i.1)
  have hm : ∀ x, φ x ∈ (w171972.ext (κ → ℝ)).U := fun x => ⟨fun m => w074565 _ _, mem_univ _⟩
  have hz : ∀ x n, (φ x).1 (e n) = w391663 e₁ e₂ x n := fun x n => by simp [φ]
  have w734129 : ∀ i, ∃ f, w704041 (w171972.ext (κ → ℝ)) 2 f ∧ ∀ x, x i = f (φ x) := by
    intro i
    by_cases hi : i ∈ range (Sum.elim e₁ e₂)
    · obtain ⟨n | n, rfl⟩ := hi
      · refine ⟨_, w201701 (.mul (w780697 (w917840 (e n))) (gi (e n, 0))), fun x => ?_⟩
        show x (e₁ n) = ((φ x).1 (e n)).re * (1 - ((φ x).1 (e n)).re * ((φ x).1 (e n)).re)⁻¹
        rw [hz, w391663, w063585]; exact (w548048 _).2.1
      · refine ⟨_, w201701 (.mono (by omega) (w325739 (w780697 (w828903 (e n))) (gi (e n, 1)) (-1))), fun x => ?_⟩
        show x (e₂ n) = ((φ x).1 (e n)).im - 3 / 4 + (-1) * (((φ x).1 (e n)).im - 3 / 4)⁻¹
        rw [hz, w391663, w918685, add_sub_cancel_left]; exact (w392643 _).2.1
    · exact ⟨_, .mono (by omega) (.gen (Or.inr ⟨.proj ⟨i, hi⟩, rfl⟩)), fun _ => rfl⟩
  choose f hf hfx using w734129
  have w366310 : Differentiable ℝ φ :=
    (differentiable_pi.2 fun m => (w517058 e₁ e₂ _ 1).differentiable (by simp)).prodMk (by fun_prop)
  intro V _ _ _ F hF Z w512847
  refine (w850934 (C := w171972.ext (κ → ℝ)) (D := w764856 L) φ 2 S _ (w739872 hS2) isOpen_univ
    (fun x _ => hm x) (fun x _ y _ h => funext fun i => by rw [hfx i x, hfx i y, h])
    (fun x _ => ⟨w366310 x, ?_⟩) ?_ (hK2 (2 * S) (κ → ℝ) (by rw [hfr, finrank_fintype_fun_eq_card]; omega))
    V F hF Z w512847).trans ?_
  · have hinj : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro ζ hζ
      funext i
      have := (hasFDerivAt_apply (𝕜 := ℝ) i x).unique
        (((w577280 (w739872 hS2) (hf i) (hm x)).hasFDerivAt.comp x
          (w366310 x).hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall (hfx i)))
      have h2 := DFunLike.congr_fun this ζ
      rwa [ContinuousLinearMap.comp_apply, hζ, map_zero] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ x).toLinearMap) (by
        rw [finrank_prod, hfr, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hc])).1 hinj⟩
  · rintro g (⟨i, rfl⟩ | hg)
    · exact ⟨f i, hf i, fun x _ => hfx i x⟩
    · obtain ⟨n, h, hh, rfl⟩ := (hL g).1 hg
      refine ⟨fun p => h (p.1 (e n)), w201701 (f := fun z : Fin N → ℂ => h (z (e n))) (.mono one_le_two ?_),
        fun x _ => by simp only [hz]⟩
      rcases w025671.1 hh with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      exacts [gi (e n, 2), gi (e n, 3), w780697 (.gen (hgen _ q hq).1), w780697 (.gen (hgen _ q hq).2)]
  · show w160848.w731930 6 _ ≤ _
    rw [show w160848.w731930 8 S = w160848.w731930 6 (w160848.w731930 1 (w160848.w731930 1 S)) by rw [w506559, w506559]]
    have hB : w524132 (w160848.w731930 1 S) := by
      show 2 ^ 16 ≤ 2 ^ S
      exact Nat.pow_le_pow_right (by norm_num) hS
    refine w566885 6 (up (k := 0) (c := 2) hB (by norm_num) ?_)
    have a1 : S ≤ w160848.w731930 1 S := w765902 1 S
    have a2 : 65536 ≤ w160848.w731930 1 S := hB
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, w279171]
    nlinarith

end w160848.K.w801682

namespace w160848.K

open Set w273655 w766571 w801682 w920401

theorem w703713 (w271445 : w847787) (w513829 : w740711) : w314734 := by
  refine ⟨⟨⟨fun {ι} _ _ S L => 16 ≤ S ∧ Fintype.card ι ≤ S ∧ ∃ (ν : Type) (_ : Fintype ν) (e₁ e₂ : ν → ι),
    Function.Injective (Sum.elim e₁ e₂) ∧ w794411 e₁ e₂ L, by norm_num, ?_⟩, ?_⟩, (w530443 0).continuous,
    fun p q h => ?_, w812283⟩
  · rintro ι _ _ S L ⟨h1, h2, ν, w151766, e₁, e₂, he, hL⟩
    refine ⟨h1, h2, w853816 w271445 hL h1, fun S' h => ⟨by omega, by omega, ν, w151766, e₁, e₂, he, hL⟩,
      ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, ν ⊕ ν, inferInstance,
        some ∘ Sum.map e₁ e₁, some ∘ Sum.map e₂ e₂, ?_, fun φ => ?_⟩, fun H P hH hP => ?_⟩
    · have a1 : ∀ a b, e₁ a = e₁ b → a = b := fun a b h => Sum.inl.inj (@he (.inl a) (.inl b) h)
      have a2 : ∀ a b, e₂ a = e₂ b → a = b := fun a b h => Sum.inr.inj (@he (.inr a) (.inr b) h)
      have a3 : ∀ a b, e₁ a ≠ e₂ b := fun a b h => Sum.inl_ne_inr (@he (.inl a) (.inr b) h)
      rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;> simp at h ⊢ <;>
        first | exact a1 _ _ h | exact a2 _ _ h | exact a3 _ _ h | exact a3 _ _ h.symm
    · rw [List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨ψ, hψ, rfl⟩ | ⟨ψ, hψ, rfl⟩) <;> obtain ⟨n, h, hh, rfl⟩ := (hL ψ).1 hψ
        exacts [⟨.inl n, h, hh, rfl⟩, ⟨.inr n, h, hh, rfl⟩]
      · rintro ⟨n | n, h, hh, rfl⟩
        exacts [Or.inl ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩, Or.inr ⟨_, (hL _).2 ⟨n, h, hh, rfl⟩, rfl⟩]
    · rw [w284523]
      have hS : v374654 (w764856 L) := ⟨isOpen_univ, by
        rintro g (⟨i, rfl⟩ | hg)
        exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (w942729 w271445 hL hg 1).contDiffOn]⟩
      refine w361913 w271445 w513829 he hL h1 h2 (ι → ℝ) (fun x i => H i x) (fun l => .congr (fun x _ => ?_)
        (w132791 Finset.univ fun i => w938940 (w254490 S _ (hH i)) (l (Pi.single i 1)))) P
        fun p hp => ⟨mem_univ _, funext (hP p hp).1, ?_⟩
      · show l (fun i => H i x) = _
        rw [pi_eq_sum_univ' (fun i => H i x), map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      · have hinj : Function.Injective (fderiv ℝ (fun x i => H i x) p) := by
          rw [fderiv_pi fun i => w577280 hS (w254490 S _ (hH i)) (mem_univ p), injective_iff_map_eq_zero]
          exact fun ζ hζ => (hP p hp).2 ζ fun i => congrFun hζ i
        exact ⟨hinj, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (fun x i => H i x) p).toLinearMap)).1 hinj⟩
  · intro ι ν _ _ w151766 e₁ e₂ S he h1 h2
    have hL : w794411 e₁ e₂ ((Finset.univ : Finset ν).toList.flatMap fun n =>
        w476069.map fun h x => h (w391663 e₁ e₂ x n)) := fun φ => by
      simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, eq_comm]
    refine ⟨_, ⟨h1, h2, ν, w151766, e₁, e₂, he, hL⟩, fun n => ?_⟩
    obtain ⟨a1, a2⟩ := (w141333 _ _).1 (w057625 (w363085.2 (Or.inl rfl)))
    obtain ⟨w747348, w583709⟩ := (w141333 _ _).1 (w711580 w271445)
    have c1 := w111675 (w250075 hL n a1)
    have c2 := w111675 (w250075 hL n a2)
    rw [pow_one] at c1 c2
    exact ⟨c1, c2, w111675 (w250075 hL n w747348), w111675 (w250075 hL n w583709)⟩
  · have a1 : w124289 p.1 = w124289 q.1 := by rw [← w063585 p.1 p.2, ← w063585 q.1 q.2]; exact congrArg _ h
    have a2 : w915658 p.2 = w915658 q.2 := by
      have := congrArg Complex.im h
      simp only [w918685] at this
      linarith
    exact Prod.ext ((w548048 p.1).2.1.trans    (by rw [a1]; exact (w548048 q.1).2.1.symm))
      ((w392643 p.2).2.1.trans (by rw          [a2]; exact (w392643 q.2).2.1.symm))

end w160848.K
