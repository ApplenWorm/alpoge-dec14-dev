module

public import P.M61821
import P.M00706

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

section w851305

private def v558972 (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def w597710 (p m : ℕ) (s : Finset ℕ) : w943200 p m := ⨆ l ∈ s, v642264 (w080701.v099498 1 l) (m + 3 - l)

private def w220987 (p m : ℕ) : w943200 p m := w597710 p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem w586116 (s : Finset ℕ) : (w597710 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem w788628 {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (v663444 l : w617383 p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem w923462 (s : Finset ℕ) : w597710 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (w788628 (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem w351418 {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : w597710 p m s ≤ hyp 1 a := fun _ w573381 =>
  w705900.2 ((Finsupp.mem_supported' _ _).1 (w923462 s w573381) a h)

omit [Fact p.Prime] in
private theorem w557630 : w220987 p m ≤ hyp 1 0 := w351418 (by simp)

omit [Fact p.Prime] in
private theorem w788578 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    w597710 p m s = v642264 (v663444 a) (m + 3 - a) ⊔ w597710 p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem w505792 {i : ℕ} (hi : i ≤ m + 1) (a : w617383 p m) : v642264 a (m + 3 - (i + 2)) = v657442 (p ^ i • a) := by
  rw [v642264, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem w745923 (i a b : ℕ) : (w353116 i a b 0 : w943200 p m) = v657442 (p ^ i • v663444 a) ⊔ v657442 (p ^ (i + 1) • v663444 b) := by
  rw [w353116, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem w961851 (i a b : ℕ) : (w353116 i a b 0 : w943200 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [w745923, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (w788628 (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (w788628 (by simp) _))

omit [Fact p.Prime] in
private theorem w112933 {i : ℕ} (hi : i ≤ m) : w220987 p m = w353116 i (v558972 m i) (v558972 m (i + 1)) 0 ⊔
    w597710 p m (((Finset.Ico 2 (m + 3)).erase (v558972 m i)).erase (v558972 m (i + 1))) := by
  rw [w220987, w788578 (a := i + 2) (by simp; omega), w505792 (by omega), w745923, v558972, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [v558972, ite_eq_left (by omega), w788578 (a := i + 1 + 2) (by simp; omega), w505792 (by omega)]
  · rw [v558972, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, v657442, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem w021669 {v : w617383 p m} (w573381 : v 0 = 1) {N : w943200 p m} (hN : N ≤ hyp 1 0) : Disjoint (v657442 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [w573381] using w705900.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem w534655 {v w : w617383 p m} {N : w943200 p m} (hw : w ∈ N) : v657442 (v + w) ⊔ N = v657442 v ⊔ N := by
  have key : ∀ {v w : w617383 p m}, w ∈ N → v657442 (v + w) ⊔ N ≤ v657442 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem w785995 {a b : ℕ} (h : a ≠ b) (χ : w335606 (ι → w702044 p)) (t : ι → w702044 p) :
    w942729 χ (v663444 b : w617383 p m) t a = 0 := by
  simp [w942729, Finsupp.single_eq_of_ne h]

end w851305

namespace w248723
def w409063 (N : w943200 p m) (x : v141761 p m ι) : Prop :=
  w249114 p (fun D i => X.w322294 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (v657442 (v663444 0)) ⊞₂ X.ζ N
variable {X} {N : w943200 p m} {x y : v141761 p m ι}
theorem w409063.v665726 : X.w409063 N (0 : v141761 p m ι) := w249114.v712382 fun D i => by rw [w370876]

private theorem w409063.shift (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) (y : v141761 p m ι) :
    w249114 p (fun D i => X.w322294 (y + x) D i ⊞₂ X.ζ N) fun D i => X.w322294 y D i ⊞₂ X.ζ N := by
  have e : ∀ z : v141761 p m ι, w249114 p (fun D i => X.w507285 y D i • (X.w322294 z D i ⊞₂ X.ζ N))
      fun D i => X.w322294 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (w249114.v712382 fun D i => by rw [w033884.w658576, X.w961198 y D i h hN]).trans ((X.w311840 y z).box (.v419109 _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((w249114.smul _ (w249114.trans hx w409063.v665726.symm)).trans e₀)

theorem w409063.add (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) (hy : X.w409063 N y) : X.w409063 N (x + y) :=
  (hy.shift h hN x).trans hx

theorem w409063.v480196 (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) : X.w409063 N (-x) := by
  have e := hx.shift h hN (-x)
  rw [neg_add_cancel] at e
  exact e.symm.trans w409063.v665726

variable (X)

private theorem w070861 : X.w409063 (w220987 p m) (w942729 (1 : w335606 (ι → w702044 p)) (v663444 (v558972 m 0))) := by
  have one : w942729 (1 : w335606 (ι → w702044 p)) (v663444 (v558972 m 0) : w617383 p m) = Finsupp.single 1 (v663444 2) := by
    simpa [w059037, v558972, MonoidAlgebra.one_def] using w614168 (p := p) (m := m) (ι := ι) 1 1 (v663444 2)
  have mem : (v663444 2 : w617383 p m) ∈ w220987 p m := by
    rw [w220987, w788578 (a := 0 + 2) (by simp), w505792 (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : w617383 p m, v 0 = 1 → X.ζ (v657442 v) ⊞₂ X.ζ (w220987 p m) = X.ζ (v657442 v ⊔ w220987 p m) := fun _ w573381 =>
    (X.w470989 (.inl (Submodule.fg_span_singleton _)) (.inl (w586116 _)) (w021669 w573381 w557630)).symm
  rw [w409063, one]
  refine ((X.w835007 _).box (.v419109 _)).trans (.v712382 fun _ _ => ?_)
  change X.ζ (v657442 (v663444 0 + (v663444 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), w534655 mem]

section Step
variable {a b : ℕ} (s t : ι → w702044 p)

variable (a b) in
private def w692588 (D : ℕ) (x : ι) : w033884 (Ω.Sub Unit) :=
  (X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (s x + t x) * (X.w868153 a (v663444 b) D (s x))⁻¹

private theorem w365128 (D : ℕ) (x : ι) (h : w480725 N) (hN : N ≤ hyp 1 a) : X.w692588 a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.w868153 a (v663444 b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.w600455 _ _ _ _ h hN).symm
  rw [w692588, mul_smul, mul_smul, inv, X.w600455 _ _ _ _ h hN, inv]

private theorem w028990 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : w335606 (ι → w702044 p)) :
    w249114 p (fun D x => X.w692588 a b s t D x • X.w322294 (w942729 χ (v663444 a)) D x)
      (X.w322294 (w942729 χ (v663444 a) + -w942729 (χ * v463679 s t) (v663444 b))) := by
  have off : ∀ (χ' : w335606 (ι → w702044 p)) {y : v141761 p m ι}, (∀ r, y r a = 0) → ∀ r, (w942729 χ' (v663444 b) + y : v141761 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, w785995 hab, hy, add_zero]
  have h₀ : ∀ r, (0 : v141761 p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.w757579 ha χ h₀ hb hab s
  have h₂ := X.w279948 ha χ (off (-(w059037 s * χ)) h₀) hb hab (s + t)
  have h₃ := X.w757579 ha χ (off (w059037 (s + t) * χ) (off (-(w059037 s * χ)) h₀)) hb hab t
  have e : w942729 (-(w059037 t * χ)) (v663444 b) + (w942729 (w059037 (s + t) * χ) (v663444 b) + (w942729 (-(w059037 s * χ)) (v663444 b) + 0)) =
      -w942729 (χ * v463679 s t) (v663444 b : w617383 p m) := by
    rw [add_zero, ← w193066, ← w193066, ← w571704, v463679]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (w942729 χ (v663444 a))] at h₁
  exact (w249114.v712382 fun D x => by rw [w692588, mul_smul, mul_smul]; rfl).trans
    ((w249114.smul _ ((w249114.smul _ h₁).trans h₂)).trans h₃)

private theorem w393750 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : w480725 N) (hN : N ≤ hyp 1 0)
    (rel : w249114 p (fun D x => X.w692588 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : w335606 (ι → w702044 p)}
    (hχ : X.w409063 N (w942729 χ (v663444 a))) : X.w409063 N (w942729 (χ * v463679 s t) (v663444 b)) := by
  have w512847 : v657442 (v663444 0 : w617383 p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (Finsupp.single_eq_of_ne ha))
  have w043798 : X.w409063 N (w942729 χ (v663444 a) + -w942729 (χ * v463679 s t) (v663444 b)) := by
    refine ((X.w028990 s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (w249114.v712382 fun D x => (w033884.w658576 _ _ _).symm).trans ((w249114.smul _ hχ).trans ?_)
    refine (w249114.v712382 fun D x => ?_).trans ((w249114.v419109 _).box rel)
    rw [w033884.w658576, X.w365128 s t D x (.inl (Submodule.fg_span_singleton _)) w512847]
  simpa using hχ.add h hN (w043798.v480196 h hN)

private theorem w519309 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    w249114 p (fun D x => X.w692588 (v558972 m i) (v558972 m (i + 1)) s t D x • X.ζ (w220987 p m)) fun _ _ => X.ζ (w220987 p m) := by
  have ne : v558972 m i ≠ v558972 m (i + 1) := by unfold v558972; split_ifs <;> omega
  have fg : (w353116 i (v558972 m i) (v558972 m (i + 1)) 0 : w943200 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [w112933 hi, X.w470989 (.inl fg) (.inl (w586116 _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (w961851 _ _ _) (w923462 _))]
  refine (w249114.v712382 fun D x => ?_).trans ((X.w172020 hi ne s t hst).box (.v419109 _))
  rw [w033884.w658576, X.w365128 s t D x (.inl (w586116 _)) (w351418 (by simp)), w692588]

end Step

private theorem w460227 (s t : ℕ → ι → w702044 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.w409063 (w220987 p m) (w942729 (∏ j ∈ Finset.range i, v463679 (s j) (t j)) (v663444 (v558972 m i))) := by
  induction i with
  | zero => exact X.w070861
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.w393750 _ _ ?_ ?_ ?_ (.inl (w586116 _)) w557630 (X.w519309 _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold v558972; split_ifs <;> omega

private theorem w271515 {χ : w335606 (ι → w702044 p)} (h : X.w409063 (w220987 p m) (w942729 χ (v663444 1))) : X.w409063 ⊥ (w942729 χ (v663444 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : w234091 p m) l, w858603 1 l (v657442 (v663444 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, w705900.1 hu]))⟩
  refine w249114.box ?_ (.v419109 _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => w015213 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · exact X.w369946 (line l (by omega)) (.inr ⟨w995239 1 0, w705900.2 (Finsupp.single_eq_of_ne (by omega))⟩)
      (fun r => w705900.2 (w785995 (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem w089585 (s t : Fin (m + 1) → ι → w702044 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.w409063 ⊥ (w942729 (∏ j, v463679 (s j) (t j)) (v663444 1)) := by
  have e := X.w460227 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, v558972, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.w271515 e

theorem w371310 {χ χ' : w335606 (ι → w702044 p)} (h : χ - χ' ∈ w001567 (ι → w702044 p) ^ (m + 1)) :
    w249114 p (X.w322294 (w942729 χ (v663444 1))) (X.w322294 (w942729 χ' (v663444 1))) := by
  have adm : w480725 (⊥ : w943200 p m) := .inl Submodule.fg_bot
  have fx : X.w409063 ⊥ (w942729 (χ - χ') (v663444 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.w409063 ⊥ (w942729 ψ (v663444 1))) ?_ ?_ ?_ ?_ (w928778 m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.w089585 s t hst
    · rw [w552403]; exact w409063.v665726
    · intro ψ ψ' _ _ hψ hψ'
      rw [w193066]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [w571704]; exact hψ.v480196 adm bot_le
  have e := fx.shift adm bot_le (w942729 χ' (v663444 1))
  rw [← w193066, add_sub_cancel, X.w727006.bot] at e
  simpa only [w360789] using e
end w248723

end w357961.w560388
