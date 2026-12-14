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
private theorem w923462 (s : Finset ℕ) :
    w597710 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ hl))

omit [Fact p.Prime] in
private theorem w351418 {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : w597710 p m s ≤ hyp 1 a :=
  (w923462 s).trans fun _ w573381 => w705900.2 ((Finsupp.mem_supported' _ _).1 w573381 a h)

omit [Fact p.Prime] in
private theorem w788578 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    w597710 p m s = v642264 (v663444 a) (m + 3 - a) ⊔ w597710 p m (s.erase a) := by
  unfold w597710
  conv_lhs => rw [← Finset.insert_erase h]
  rw [Finset.iSup_insert]
  rfl

omit [Fact p.Prime] in
private theorem w505792 {i : ℕ} (hi : i ≤ m + 1) (a : w617383 p m) :
    v642264 a (m + 3 - (i + 2)) = v657442 (p ^ i • a) := by
  rw [v642264, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem w961851 (i a b : ℕ) :
    (w353116 i a b 0 : w943200 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [w353116, _root_.zero_smul, add_zero]
  refine sup_le ?_ ?_ <;>
    exact (Submodule.span_singleton_le_iff_mem _ _).2
      (nsmul_mem (Finsupp.single_mem_supported _ _ (by simp)) _)

omit [Fact p.Prime] in
private theorem w112933 {i : ℕ} (hi : i ≤ m) : w220987 p m = w353116 i (v558972 m i) (v558972 m (i + 1)) 0 ⊔
    w597710 p m (((Finset.Ico 2 (m + 3)).erase (v558972 m i)).erase (v558972 m (i + 1))) := by
  have h0 : v558972 m i = i + 2 := by unfold v558972; split <;> omega
  rw [w220987, h0, w788578 (a := i + 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
    w505792 (i := i) (by omega), w353116, _root_.zero_smul,
    add_zero, sup_assoc]
  congr 1
  rcases Nat.lt_or_ge i m with h | h
  · have h1 : v558972 m (i + 1) = i + 3 := by unfold v558972; split <;> omega
    rw [h1,
      w788578 (a := i + 3) (Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩),
      w505792 (i := i + 1) (by omega)]
  · have h1 : v558972 m (i + 1) = 1 := by unfold v558972; split <;> omega
    have e1 : (p ^ (i + 1) • v663444 1 : w617383 p m) = 0 := by
      rw [show i + 1 = m + 1 by omega,     ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))),
        ZMod.natCast_self, _root_.zero_smul]
    have hs : ((Finset.Ico 2 (m + 3)).erase (i + 2)).erase 1 =
        (Finset.Ico 2 (m + 3)).erase (i    + 2) :=
      Finset.erase_eq_self.2 (by simp)
    rw [h1, e1, show v657442 (0 : w617383 p m) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl, bot_sup_eq,
      hs]

omit [Fact p.Prime] in
private theorem w113902 {v : w617383 p m} {c : ℕ} (h : v c = 0) : v657442 v ≤ hyp 1 c :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 h)

omit [Fact p.Prime] in
private theorem w021669 {v : w617383 p m} (w573381 : v 0 = 1) {N : w943200 p m} (hN : N ≤ hyp 1 0) :
    Disjoint (v657442 v) N := by
  rw [Submodule.disjoint_def]
  intro w hw hw'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hc : c = 0 := by simpa [w573381] using w705900.1 (hN hw')
  rw [hc, _root_.zero_smul]

omit [Fact p.Prime] in
private theorem w534655 {v w : w617383 p m} {N : w943200 p m} (hw : w ∈ N) :
    v657442 (v + w) ⊔ N = v657442 v ⊔ N := by
  have key : ∀ {v w : w617383 p m}, w ∈ N → v657442 (v + w) ⊔ N ≤ v657442 v ⊔ N := fun {v w} hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self v) hw)) le_sup_right
  have k' := key (v := v + w) (neg_mem hw)
  rw [add_neg_cancel_right] at k'
  exact le_antisymm (key hw) k'

end w851305

namespace w248723
def w409063 (N : w943200 p m) (x : v141761 p m ι) : Prop :=
  w249114 p (fun D i => X.w322294 x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (v657442 (v663444 0)) ⊞₂ X.ζ N
variable {X} {N : w943200 p m} {x y : v141761 p m ι}
theorem w409063.v665726 : X.w409063 N (0 : v141761 p m ι) :=
  w249114.v712382 fun D i => by rw [X.w370876]

private theorem w409063.shift (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) (y : v141761 p m ι) :
    w249114 p (fun D i => X.w322294 (y + x) D i ⊞₂ X.ζ N) fun D i => X.w322294 y D i ⊞₂ X.ζ N := by
  have L : ∀ z, w249114 p (fun D i => X.w507285 y D i • (X.w322294 z D i ⊞₂ X.ζ N))
      fun D i => X.w322294 (y + z) D i ⊞₂ X.ζ N := fun z =>
    (w249114.v712382 fun D i => by rw [w033884.w658576, X.w961198 y D i h hN]).trans
      ((X.w311840 y z).box (w249114.v419109 fun _ _ => X.ζ N))
  unfold w409063 at hx
  refine (L x).symm.trans ((hx.smul (X.w507285 y)).trans ?_)
  simpa only [add_zero, X.w370876] using L 0

theorem w409063.add (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) (hy : X.w409063 N y) :
    X.w409063 N (x + y) :=
  (w409063.shift h hN hy x).trans hx

theorem w409063.v480196 (h : w480725 N) (hN : N ≤ hyp 1 0) (hx : X.w409063 N x) : X.w409063 N (-x) := by
  have S := w409063.shift h hN hx (-x)
  rw [neg_add_cancel] at S
  exact S.symm.trans (w249114.v712382 fun D i => by rw [X.w370876])

variable (X)

private theorem w070861 : X.w409063 (w220987 p m) (w942729 (1 : w335606 (ι → w702044 p)) (v663444 (v558972 m 0))) := by
  have h0 : v558972 m 0 = 2 := by unfold v558972; split <;> omega
  have e : w942729 (1 : w335606 (ι → w702044 p)) (v663444 (v558972 m 0) : w617383 p m) = Finsupp.single 1 (v663444 2) := by
    simpa [h0, w793777] using w614168 (p := p) (m := m) (1 : ℤ) (1 : ι → w702044 p) (v663444 2)
  have mem : (v663444 2 : w617383 p m) ∈ w220987 p m := by
    rw [w220987, w788578 (a := 2) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩), w505792 (i := 0) (by omega),
      pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have z (v : w617383 p m) (w573381 : v 0 = 1) : X.ζ (v657442 v ⊔ w220987 p m) = X.ζ (v657442 v) ⊞₂ X.ζ (w220987 p m) :=
    X.w470989 (.inl (Submodule.fg_span_singleton _)) (.inl (w586116 _))
      (w021669 w573381 (w351418 (by simp)))
  unfold w409063
  rw [e]
  refine ((X.w835007 (v663444 2)).box (w249114.v419109 fun _ _ => X.ζ (w220987 p m))).trans (w249114.v712382 fun D i => ?_)
  show X.ζ (v657442 (v663444 0 + (v663444 2 : w617383 p m).erase 0)) ⊞₂ X.ζ (w220987 p m) = _
  rw [Finsupp.erase_single_ne (by decide : (0 : ℕ) ≠ 2),
    ← z _ (by simp), w534655 mem, z _ (by simp)]

section Step
variable {a b : ℕ} (s t : ι → w702044 p)

variable (a b) in
private def w692588 (D : ℕ) (x : ι) : w033884 (Ω.Sub Unit) :=
  (X.w868153 a (v663444 b) D (t x))⁻¹ * X.w868153 a (v663444 b) D (s x + t x) * (X.w868153 a (v663444 b) D (s x))⁻¹

private theorem w365128 (D : ℕ) (x : ι) (h : w480725 N) (hN : N ≤ hyp 1 a) :
    X.w692588 a b s t D x • X.ζ N = X.ζ N := by
  have g := fun r => X.w600455 a (v663444 b) D r h hN
  rw [w692588, mul_smul, mul_smul, inv_smul_eq_iff.2 (g (s x)).symm, g,
    inv_smul_eq_iff.2 (g (t x)).symm]

private theorem w028990 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : w335606 (ι → w702044 p)) :
    w249114 p (fun D x => X.w692588 a b s t D x • X.w322294 (w942729 χ (v663444 a)) D x)
      (X.w322294 (w942729 χ (v663444 a) + -w942729 (χ * v463679 s t) (v663444 b))) := by
  have h0 : ∀ u, (0 : v141761 p m ι) u a = 0 := fun _ => rfl
  have h1 := w136671 hab (-(w059037 s * χ)) h0
  have h2 := w136671 hab (w059037 (s + t) * χ) h1
  refine (w249114.v712382 fun D x => ?_).trans
    ((((X.w757579 ha χ h0 hb hab s).smul fun D x => X.w868153 a (v663444 b) D (s x + t x)).smul
      fun D x => (X.w868153 a (v663444 b) D (t x))⁻¹).trans
    (((X.w279948 ha χ h1 hb hab (s + t)).smul fun D x => (X.w868153 a (v663444 b) D (t x))⁻¹).trans
      ((X.w757579 ha χ h2 hb hab t).trans (w249114.v712382 fun D x => congrArg (X.w322294 · D x)
        (by rw [add_zero, ← w193066, ← w193066, ← w571704, v463679]; congr 2; ring)))))
  rw [w692588, mul_smul, mul_smul, add_zero]

private theorem w393750 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : w480725 N)
    (hN : N ≤ hyp 1 0)
    (rel : w249114 p (fun D x => X.w692588 a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : w335606 (ι → w702044 p)}
    (hχ : X.w409063 N (w942729 χ (v663444 a))) : X.w409063 N (w942729 (χ * v463679 s t) (v663444 b)) := by
  have H : X.w409063 N (w942729 χ (v663444 a) + -w942729 (χ * v463679 s t) (v663444 b)) := by
    have hz : (v657442 (v663444 0) : w943200 p m) ≤ hyp 1 a :=
      w113902 (Finsupp.single_eq_of_ne ha)
    unfold w409063 at hχ ⊢
    refine ((X.w028990 s t ha hb hab χ).box rel).symm.trans ?_
    refine (w249114.v712382 fun D x => (w033884.w658576 _ _ _).symm).trans
      ((hχ.smul (X.w692588 a b s t)).trans ?_)
    refine (w249114.v712382 fun D x => ?_).trans ((w249114.v419109 fun _ _ => X.ζ (v657442 (v663444 0))).box rel)
    rw [w033884.w658576, X.w365128 s t D x (.inl (Submodule.fg_span_singleton _)) hz]
  simpa using (w409063.v480196 h hN H).add h hN hχ

private theorem w519309 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    w249114 p (fun D x => X.w692588 (v558972 m i) (v558972 m (i + 1)) s t D x • X.ζ (w220987 p m))
      fun _ _ => X.ζ (w220987 p m) := by
  have hab : v558972 m i ≠ v558972 m (i + 1) := by unfold v558972; split <;> split <;> omega
  have w090126 : w480725 (w353116 i (v558972 m i) (v558972 m (i + 1)) 0 : w943200 p m) :=
    .inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
  rw [w112933 hi, X.w470989 w090126 (.inl (w586116 _))
    ((Finsupp.disjoint_supported_supported (by simp)).mono (w961851 _ _ _)
      (w923462 _))]
  exact (w249114.v712382 fun D x => w033884.w658576 _ _ _).trans ((X.w172020 hi hab s t hst).box
    (w249114.v712382 fun D x => X.w365128 s t D x (.inl (w586116 _)) (w351418 (by simp))))

end Step

private theorem w460227 (s t : ℕ → ι → w702044 p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ}
    (hi : i ≤ m + 1) :
    X.w409063 (w220987 p m) (w942729 (∏ j ∈ Finset.range i, v463679 (s j) (t j)) (v663444 (v558972 m i))) := by
  induction i with
  | zero => rw [Finset.prod_range_zero]; exact X.w070861
  | succ i ih =>
    rw [Finset.prod_range_succ]
    exact X.w393750 (s i) (t i) (by unfold v558972; split <;> omega) (by unfold v558972; split <;> omega)
      (by unfold v558972; split <;> split <;> omega) (.inl (w586116 _)) (w351418 (by simp))
      (X.w519309 (s i) (t i) (by omega) (h i)) (ih (by omega))

private theorem w271515 {χ : w335606 (ι → w702044 p)} (h : X.w409063 (w220987 p m) (w942729 χ (v663444 1))) :
    X.w409063 ⊥ (w942729 χ (v663444 1)) := by
  obtain ⟨c, hc⟩ := h
  refine w249114.box ⟨c, hc.mono fun D hD i => X.w015213 1 (Finset.Ico 2 (m + 3))
    (j := fun l => m + 3 - l) (fun l hl => by simp at hl; omega)
    (fun l hl => ?_) (fun l hl => ?_) (hD i)⟩
    (w249114.v419109 _)
  all_goals
    have w667311 : 2 ≤ l := (Finset.mem_Ico.1 hl).1
    have w308160 : l ≠ 0 := by omega
  · refine X.w369946 (W := hyp 1 l) (fun u hu => .inl ⟨Submodule.fg_span_singleton _,
      w113902 ?_⟩)
      (.inr ⟨w995239 1 0, w705900.2 (Finsupp.single_eq_of_ne w308160.symm)⟩)
      (fun t => by
        rw [w106358]
        exact zsmul_mem (w705900.2 (Finsupp.single_eq_of_ne (show l ≠ 1 by omega))) _)
      D i
    simpa [Finsupp.erase_ne w308160, Finsupp.single_eq_of_ne w308160] using w705900.1 hu
  · exact Over.zeta (X := X) (.inl ⟨Submodule.fg_span_singleton _,
      w113902 (Finsupp.single_eq_of_ne w308160)⟩)

theorem w089585 (s t : Fin (m + 1) → ι → w702044 p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.w409063 ⊥ (w942729 (∏ j, v463679 (s j) (t j)) (v663444 1)) := by
  have e :=
    X.w460227 (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ _ => h _ _) le_rfl
  rw [show v558972 m (m + 1) = 1 by unfold v558972; split <;> omega, Finset.prod_range] at e
  simpa only [Fin.ofNat_val_eq_self] using X.w271515 e

theorem w371310 {χ χ' : w335606 (ι → w702044 p)} (h : χ - χ' ∈ w001567 (ι → w702044 p) ^ (m + 1)) :
    w249114 p (X.w322294 (w942729 χ (v663444 1))) (X.w322294 (w942729 χ' (v663444 1))) := by
  have A : w480725 (⊥ : w943200 p m) := .inl Submodule.fg_bot
  have B : (⊥ : w943200 p m) ≤ hyp 1 0 := bot_le
  have F : X.w409063 ⊥ (w942729 (χ - χ') (v663444 1)) := by
    have hc := w928778 m h
    generalize χ - χ' = z at hc ⊢
    induction hc using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨s, t, hst, rfl⟩ := hx; exact X.w089585 s t hst
    | zero => rw [w552403]; exact w409063.v665726
    | add x y _ _ hx hy => rw [w193066]; exact hx.add A B hy
    | neg x _ hx => rw [w571704]; exact hx.v480196 A B
  have S := w409063.shift A B F (w942729 χ' (v663444 1))
  rw [← w193066, add_sub_cancel] at S
  simpa only [X.w727006.bot, w360789] using S
end w248723

end w357961.w560388
