module

public import P.M65327
public import P.M23067
public import P.M84438
public import P.M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

section Flat

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X}

theorem w351987 (hK : w062227 K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem w119550 (hK : w062227 K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := w351987 hK fun x hx => hl x (by simp [hx])
    rw [← hK.v084743 (hl b (by simp)) (hl a (by simp)) hf, ← hK.v084743 (hl a (by simp)) (hl b (by simp)) hf,
      w661912 a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem w097220 (hK : w062227 K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.v084743 (hl a (by simp))
      (w351987 hK fun x hx => hl x (by simp [hx])) (w351987 hK hl')]

theorem w241296 {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : w062227 K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    w381257 Finset.univ u =
      w381257 Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ w381257 Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold w381257
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← w097220 hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine w119550 hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : w883580.w178017}

theorem w110385 {Γ : Type} {Z : w131897 → Γ} {u : w.A.M.F} (hu : w080701.v050344 Z u) : w831599 Z u = u := by
  unfold w831599
  exact v767560.w999090 (w848504.w014900 (w140289 Z).1 (w140289 Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem w495103 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : w865886 d V (d (Sum.inl a)) = V.1 a := by
  simp [w865886]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem w109604 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : w865886 d V (d (Sum.inr b)) = V.2 b := by
  simp [w865886]

theorem w258465 (F : ∀ α, w889322 w (ZMod (q α))) (X : w131897 → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : w369767 X) : (w505920 d (w889322.v361912 F)).Y X = (w889322.v361912 fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := w264918 (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hUX.symm⟩
  have hV : w369767 fun o => w865886 d (v908891 X U o) := w723595 (w230651 d) _ w651203
  have w512847 := w834876 (E := fun α o => w865886 d (v908891 X U o) α) |>.1 hV
  have w254376 : ∀ α, w521195 ((F α).Y fun o => w865886 d (v908891 X U o) α) ∧
      w080701.v050344 (fun o => w865886 d (v908891 X U o) α) ((F α).Y fun o => w865886 d (v908891 X U o) α) :=
    fun α => ⟨w518011 ((F α).mean _ (w512847.1 α)), (F α).fix _ (w512847.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := w525773 w512847.2 w254376
  have w028350 : (fun a => (F (d (Sum.inl a))).Y fun o => w865886 d (v908891 X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact w495103 d _ a
  have w551031 : (fun b => (F (d (Sum.inr b))).Y fun o => w865886 d (v908891 X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact w109604 d _ b
  have hfix : w080701.v050344 X ((w889322.v361912 fun a => F (d (Sum.inl a))).Y X) :=
    (w889322.v361912 fun a => F (d (Sum.inl a))).fix X hX
  have w182589 : w080701.v050344 U ((w889322.v361912 fun b => F (d (Sum.inr b))).Y U) :=
    (w889322.v361912 fun b => F (d (Sum.inr b))).fix U hU
  have w679236 : w521195 ((w889322.v361912 fun b => F (d (Sum.inr b))).Y U) :=
    w518011 ((w889322.v361912 fun b => F (d (Sum.inr b))).mean U hU)
  rw [w505920, w870069 _ X U w651203]
  change w831599 X (w381257 Finset.univ fun α => (F α).Y fun o => w865886 d (v908891 X U o) α) = _
  rw [w241296 hK d hxK, w028350, w551031, w661912]
  change w831599 X ((w889322.v361912 fun b => F (d (Sum.inr b))).Y U ⊞₂ (w889322.v361912 fun a => F (d (Sum.inl a))).Y X) = _
  rw [w106827 hUX (fun _ _ e => e) w679236 w182589 hfix, w110385 hfix]

theorem w708697 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : w080701.v527728 f) (hg : w080701.v527728 g) (y : w889322 w Γ) : v663963 f hf y = v663963 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem w193664 : (w865886 d (q := q)) = fun V => (w648824.w313860 d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [w495103]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [w109604]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem w957029 (y : w889322 w (Box q)) : w505920 d y = w648824.w821806 d.symm y := by
  unfold w505920 w648824.w821806
  congr 1
  exact w708697 (w193664 d) _ _ _

end Drop

theorem w604286 {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : w889322 w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : w648824.w974681 sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : w648824.w974681 sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X w611673 => (hd A X w611673).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem w135850 {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (w908310 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have w313674 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have w083861 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have w187120 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have w332728 : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast w332728, (le_max_left _ _).trans w083861, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans w083861)
  · have w154330 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have w565757 : 0 ≤ Real.log T := Real.log_nonneg w857782
    have w260099 : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log w332728 w187120
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at w260099
          linarith
        · rw [max_eq_left hle] at w260099
          linarith

end w920300.w502244
