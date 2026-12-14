import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588.w153748

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem w433295 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem w554378 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : v885827 b ν W) {v : V}
    (w573381 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := w430315.v361618 v (by rw [hs]; exact w573381)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem w287042 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (w573381 : v ∈ W) :
    v687809 ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, w573381, rfl, rfl⟩

theorem w765695 (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    v687809 ν f W y = v687809 ν f Y y := by
  unfold v687809
  congr 1
  ext s
  constructor
  · rintro ⟨v, w573381, hfv, rfl⟩
    exact ⟨v, hYX v w573381 (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, w573381, hfv, rfl⟩
    exact ⟨v, hY w573381, hfv, rfl⟩

end Linear

theorem w931109 {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section w854257

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w760816 {V : Type} [AddCommGroup V] [Module Ω V] {ν : w267866 L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : w092911 ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem w390442 (hM : w379270) (hb : v696127 L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : w267866 L t → V → ℝ≥0) : w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : w267866 L t => w553964 (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [w553964]
  have h2 : (fun b : w267866 L t => w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [w907786, w553964]
  unfold w180682
  rw [h2]
  rw [h1] at h
  exact h

theorem w174159 (hQ : w369092) (hb : v696127 L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : w267866 L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : w092911 ν U) (hS : S ≤ U) :
    w092911 (fun b => v687809 (ν b) S.mkQ U) (U.map S.mkQ) ∧
      w180682 (fun b => v687809 (ν b) S.mkQ U) (U.map S.mkQ) = w180682 ν U - w180682 ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := w760816 hU
  have hr := w433295 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem w588990 (hQ : w369092) (hD : w926366) (hb : v696127 L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : w267866 L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : w092911 ν W)
    (hS : S ≤ W) (hn : w961709 ν W a) : w961709 (fun b => v687809 (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold w961709
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have w246507 : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : w092911 ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := w174159 hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := w174159 hQ hb ν hY w246507
  have hc : w180682 (fun b => v687809 (ν b) S.mkQ W) X =
      w180682 (fun b => v687809 (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    w986376 fun b y hy => w765695 (ν b) S.mkQ hYW (fun v w573381 hfv => ⟨w573381, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem w072356 (hN : w041818) (hM : w379270) (hD : w926366) (hL : w355628) (hQ : w369092)
    (w419093 : w797572) (hS : w424252) (hb : v696127 L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : w267866 L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : w092911 ν' W') (hn' : w961709 ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : w267866 L t → V → ℝ≥0) (w838454 : w267866 L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → w092911 ν W → w961709 ν W a →
      w092911 w838454 (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', w838454 b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ w180682 w838454 (Submodule.map₂ g W W') := by
  have := w760816 hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν w838454 g W hr hW hn hU hg
    have := w760816 hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, w390442 hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν w838454 g W hr hW hn hU hg
    have := w760816 hW
    have w547309 : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, w002246, w961853, w624778⟩ := hS L Ω t hb V V V ν W ε hW w547309 hε
    have w784412 : -a ≤ w180682 ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [w390442 hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have w377764 : -a - ε ≤ w525959 ν v := by linarith
    have w695467 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g w002246 hx
    have hA₁ : w092911 w838454 (W'.map (g v)) := hD L Ω t hb V'' V'' V'' w838454 _ _ hU w695467
    have w706694 := hL L Ω t hb V V V ν W v hW w002246 w961853
    have w428092 := w419093 L Ω t hb V' V'' V' ν' w838454 (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => w554378 (hW.1 b) w002246 w961853) w706694.1 (fun b v' hv' => hg b v w002246 v' hv')
    have hr₁ := w433295 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have w429525 : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ w180682 w838454 (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have w920957 : w525959 ν v = v463997 fun b => w553964 (ν b v) := rfl
      rw [← w920957] at w428092
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have w755951 : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have w110178 : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', w755951 v' hv']
    have w919338 : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [w110178 w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← w110178 w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have w886785 : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr w002246
    obtain ⟨w813031, -, w117638⟩ := w174159 hQ hb ν hW w886785
    obtain ⟨hAU, w215369, w116464⟩ := w174159 hQ hb w838454 hU w695467
    have w531456 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [w117638, hr, finrank_span_singleton w961853]
        push_cast
        ring
      exact_mod_cast h1
    have w010294 := w588990 hQ hD hb ν hW w886785 hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        v687809 (w838454 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          v687809 (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, w446629⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).w799526 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← w446629, ← hfw, w110178 w v' hv']
      exact (w287042 _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← w919338] at hAU w215369 w116464
    have w680186 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => v687809 (ν b) (Ω ∙ v).mkQ W)
      (fun b => v687809 (w838454 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) w531456 w813031 w010294 hAU hbound
    rw [w215369, w116464] at w680186
    linarith

end w854257

end w439130.w902588.w153748

namespace w439130.w902588

open Module w153748

theorem w862238 : w229676 := by
  intro hN hM hD _ hL hQ w419093 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' w838454 f W W' a a' hW hW'
    hU hf hn hn'
  unfold w961709
  intro U' hU'
  obtain ⟨w665042, w877104, hrq⟩ := w174159 hQ hb w838454 hU hU'
  rw [Submodule.map_map₂] at w665042 w877104 hrq
  rw [← hrq, ← w877104]
  refine w931109 (Nat.cast_nonneg _) fun ε hε => ?_
  refine w072356 hN hM hD hL hQ w419093 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn w665042 fun b v w573381 v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (w287042 _ _ _ (Submodule.apply_mem_map₂ f w573381 hv')).trans (hf b v w573381 v' hv')

end w439130.w902588
