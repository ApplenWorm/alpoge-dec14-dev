module
public import P.M46427
public import P.M31024
public import P.M30734
import P.M49789
import P.M35367

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : w131897 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}


private theorem w789818 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) :
    w369767 (v908891 (fun ω => E ω + E' ω) E') ∧ w369767 (v908891 E fun ω => -(E ω + E' ω)) := by
  refine ⟨w352282.w082672 hE, ?_⟩
  have hf : Function.Involutive (fun x : ZMod (p ^ n) × ZMod (p ^ n) => (x.1, -(x.1 + x.2))) := by
    intro x
    ext <;> simp
  have h := w352282.w879404 hE hf.bijective
  convert h using 1
  funext ω
  rfl

private theorem w393642 (ha : w849085 n a) (θ : ℝ≥0) : w849085 n (fun i μ => min (a i μ) θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem w277247 (ha : w849085 n a) (θ : ℝ≥0) : w849085 n (fun i μ => a i μ - θ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [hz m hm']

private theorem w713439 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    ((fun i μ => min (a i μ) θ) + fun i μ => a i μ - θ) = a := by
  funext i μ
  simp only [Pi.add_apply]
  rcases le_total (a i μ) θ with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem w141203 (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => a i μ - θ) =
      (θ : ℝ) * v296260 p n (fun i μ => a i μ - θ) := by
  simp only [v376252, v296260, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w357961.w560388.w025060, w357961.w560388.w254600]
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs
  · rcases le_total (a i μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · simp [min_eq_right h]
  · simp

omit [W.IsDense] in
private theorem w757483 (E E' : w131897 → ZMod (p ^ n)) :
    w851296 W (fun ω => E ω + -(E ω + E' ω)) = w851296 W E' := by
  have h : (fun ω => E ω + -(E ω + E' ω)) = fun ω => -E' ω := funext fun ω => by abel
  rw [h]
  exact w715882 (fun ω ω' hω => by simp [hω]) (fun ω ω' hω => by simpa using hω)

private theorem w871798 {A B C w385141 w507285 gy w382937 my f f' t u : ℝ} (h1 : A + t * (w382937 + t * f) ≤ B)
    (h2 : w507285 + t * w382937 + (u ^ 2 * f' + u * my) + C ≤ A) (h3 : u * my + w385141 ≤ C) (h4 : gy ≤ w385141) :
    w507285 + t ^ 2 * f + 2 * t * w382937 + (gy + u ^ 2 * f' + 2 * u * my) ≤ B := by
  nlinarith

private theorem w095355 {l r d : ℝ} (_hd : 0 ≤ d) (h1 : l ≤ r) (h2 : r ≤ (l + r - d ^ 2) / 2) : d ≤ 0 := by
  nlinarith

private theorem w213201 {τ : Type} [Fintype τ] [DecidableEq τ] {G : w131897 → τ → ZMod (p ^ n)} (hG : w369767 G) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α x, Cone (S.w083519 n (fun ω => G ω α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, w521195 x ∧ v050344 G x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.w083519 n (fun ω => G ω α)) x → Cone (S.w083519 n (fun ω => G ω α')) x' →
        w530770 x x' = 0 :=
  S.w500293 (E := fun α ω => G ω α) hG

omit [W.IsDense] in
private theorem w906807 {τ : Type} [Fintype τ] [DecidableEq τ] {G : w131897 → τ → ZMod (p ^ n)} (hG : w369767 G)
    (α : τ) : w369767 fun ω => G ω α :=
  ((w834876 (E := fun α ω => G ω α)).1 hG).1 α

private def w148854 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def w141923 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private def w269279 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [W.IsDense] in
private theorem w786719 {E E' : w131897 → σ → ZMod (p ^ n)} (h : w369767 (v908891 E E')) (α : σ) :
    w369767 (v908891 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (w904530 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

theorem w470268 (ha : w849085 n a) {θ T : ℝ≥0} (hT : ∀ μ ∈ v383305 p, a 0 μ ≤ T) {E' : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E E')) :
    (w255659 S n a (fun ω => E ω + E' ω) ⊞₂ θ • w851296 W E') ⊞₂ T • w851296 W E =
      (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂
        (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') := by
  obtain ⟨hpX, w237598⟩ := w789818 hE
  have w238190 := w393642 ha θ
  have w343995 := w277247 ha θ
  have w087680 : w369767 E := hE.v206528
  have w143549 : w369767 E' := hE.snd
  have w275999 : w369767 (fun ω => E ω + E' ω) := hpX.v206528
  have w537415 : Indep E E' := hE.v255836
  have w946675 : Indep (fun ω => E ω + E' ω) E' := hpX.v255836
  have w824006 : w521195 (w851296 W E) := w386961 w087680.1
  have w461042 : v050344 E (w851296 W E) := w866599 w087680.1
  have w061676 : w521195 (w851296 W E') := w386961 w143549.1
  have w448574 : v050344 E' (w851296 W E') := w866599 w143549.1
  have w766565 := w140289 (X := W.M.F) (fun ω => E ω + E' ω)
  have w879939 := w140289 (X := W.M.F) E
  have w566954 := w140289 (X := W.M.F) E'
  have w140031 : v050344 E (T • w851296 W E) := w879939.1.smul T _ w461042
  have w845464 : v050344 E' (θ • w851296 W E') := w566954.1.smul θ _ w448574
  have hxE := And.intro ((w005909 S w238190).w252960 E w087680) ((w005909 S w238190).eqv.v062926 w087680)
  have w912682 := And.intro ((w005909 S w238190).w252960 _ w275999) ((w005909 S w238190).eqv.v062926 w275999)
  have w793224 := And.intro ((w005909 S w343995).w252960 _ w275999) ((w005909 S w343995).eqv.v062926 w275999)
  have w896933 := And.intro ((w005909 S w343995).w252960 E' w143549) ((w005909 S w343995).eqv.v062926 w143549)
  have w913887 : w521195 (w255659 S n a fun ω => E ω + E' ω) := (w005909 S ha).w252960 _ w275999
  have w983202 : w357961.w560388.Cone (S.w083519 n E) (w851296 W E) := w357961.w560388.Cone.gen (Or.inr (Or.inr rfl))
  have w428499 : w357961.w560388.Cone (S.w083519 n E') (w851296 W E') := w357961.w560388.Cone.gen (Or.inr (Or.inr rfl))
  have w269112 := (S.w152097 w087680).2 _ (w357961.w560388.Cone.box (w616143 S w238190) (w357961.w560388.Cone.smul T w983202))
  have w081192 := (S.w152097 w087680).2 _
    (w357961.w560388.Cone.box (w357961.w560388.Cone.box (w616143 S w238190) (w357961.w560388.Cone.smul T w983202)) (w616143 S w238190))
  have w769845 := (S.w152097 w143549).2 _
    (w357961.w560388.Cone.box (w616143 S w343995 (E := E')) (w357961.w560388.Cone.smul θ w428499))
  have w459039 : w255659 S n a (fun ω => E ω + E' ω) =
      w255659 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂
        w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := w890105 S w238190 w343995 w275999
    rwa [w713439] at h
  have w367924 : w255659 S n (fun i μ => min (a i μ) θ) (fun ω => E ω + E' ω) ⊞₂ θ • w851296 W E' =
      w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E' :=
    w465249 S id w238190 (fun μ _ => min_le_right _ _) w087680 w537415
  have w931733 : w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • w851296 W E =
      w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ T • w851296 W E := by
    have h := w465249 S id w343995 (ϱ := T) (fun μ hμ => tsub_le_self.trans (hT μ hμ)) w143549 w537415.symm
    have hX : (fun ω => E' ω + id (E ω)) = fun ω => E ω + E' ω := funext fun ω => add_comm _ _
    rwa [hX] at h
  have w421781 : w831599 E (w255659 S n a (fun ω => E ω + E' ω) ⊞₂ θ • w851296 W E') =
      w255659 S n (fun i μ => min (a i μ) θ) E := by
    have h := w295944 (W := W) (w005909 S ha).eqv θ w237598
    rw [w519680 S ha θ w087680, w175288 S ha w275999, w757483] at h
    exact h.symm
  have w255218 : w530770 (w255659 S n a (fun ω => E ω + E' ω) ⊞₂ θ • w851296 W E') (w851296 W E) ≤
      w530770 (w255659 S n (fun i μ => min (a i μ) θ) E) (w851296 W E) := by
    rw [← w421781]
    exact (w304560 w879939.1 w879939.2 _).2.2.1 _ w461042
  have Hp : w255659 S n a (fun ω => E ω + E' ω) ⊞₂ θ • w851296 W E' =
      (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂
        w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) := by
    have h := (w986775 w946675 w912682.1 w793224.1 (by rw [← w459039]; exact w913887) w912682.2 w793224.2 w845464 w566954.1.zero).2.2
    rw [w360789, w360789] at h
    rw [w459039, ← h, w367924]
  have w619460 : (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂
        (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') =
      (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂
        (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • w851296 W E) := by
    have h := (w986775 w537415 hxE.1 (w824006.smul T) w269112.1 hxE.2 w140031 w845464 w896933.2).2.2
    rw [w661912 (w255659 S n (fun i μ => a i μ - θ) E'), ← h, w661912 (T • w851296 W E), w931733]

  have w665078 := (S.w152097 w087680).1
  have w138610 := (S.w152097 w143549).1
  have w302480 : w255659 S n (fun i μ => min (a i μ) θ) E ∈ {z | w357961.w560388.Cone (S.w083519 n E) z} := w616143 S w238190
  have w279375 : T • w851296 W E ∈ {z | w357961.w560388.Cone (S.w083519 n E) z} := w357961.w560388.Cone.smul T w983202
  have mF : w851296 W E ∈ {z | w357961.w560388.Cone (S.w083519 n E) z} := w983202
  have w957245 : w255659 S n (fun i μ => a i μ - θ) E' ∈ {z | w357961.w560388.Cone (S.w083519 n E') z} := w616143 S w343995 (E := E')
  have w346419 : θ • w851296 W E' ∈ {z | w357961.w560388.Cone (S.w083519 n E') z} := w357961.w560388.Cone.smul θ w428499
  have e1 : w225675 (w255659 S n (fun i μ => min (a i μ) θ) E) ^ 2 = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) := by rw [← w206583, w789026 S w238190 w238190 w087680]
  have e2 : w225675 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← w206583, w789026 S w343995 w343995 w275999]
  have w376330 : w225675 (w255659 S n (fun i μ => a i μ - θ) E') ^ 2 = v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by rw [← w206583, w789026 S w343995 w343995 w143549]
  have w694113 : w530770 (w851296 W E) (w255659 S n (fun i μ => min (a i μ) θ) E) = v296260 p n (fun i μ => min (a i μ) θ) := w611898 S w238190 w087680
  have w033666 : w530770 (w851296 W E') (w255659 S n (fun i μ => a i μ - θ) E') = v296260 p n (fun i μ => a i μ - θ) := w611898 S w343995 w143549
  have w574061 : w530770 (w255659 S n (fun i μ => min (a i μ) θ) E) (w851296 W E') = 0 := by
    simpa using w352282.w437832 w537415 hxE.1 hxE.2 w566954.1.zero w448574
  have w727708 : w530770 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) = (θ : ℝ) * v296260 p n (fun i μ => a i μ - θ) := by
    rw [← w367924, w661912, w352282.w437832 w946675.symm (w061676.smul θ) w845464 w912682.2 w793224.2, w789026 S w238190 w343995 w275999,
      w141203]
  have w586233 : w530770 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') = 0 := by
    simpa using w352282.w437832 w537415 w269112.1 w269112.2 w566954.1.zero w769845.2
  have w734877 : w530770 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') = w530770 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) (w255659 S n (fun i μ => min (a i μ) θ) E) + w530770 (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') (θ • w851296 W E') :=
    (w986775 w537415 w269112.1 hxE.1 w081192.1 w269112.2 hxE.2 w769845.2 w845464).2.1
  have w089285 : w530770 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) (w255659 S n (fun i μ => min (a i μ) θ) E) = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) * v296260 p n (fun i μ => min (a i μ) θ) := by
    rw [w044525, w665078.add _ w302480 _ w279375 _ w302480, w206583, e1, w659468, w044525, w694113]
  have w931234 : w530770 (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') (θ • w851296 W E') = (θ : ℝ) ^ 2 * w225675 (w851296 W E') ^ 2 + (θ : ℝ) * v296260 p n (fun i μ => a i μ - θ) := by
    rw [w044525, w138610.add _ w957245 _ w346419 _ w346419, w126598, w033666, w335579, w206583]
    ring
  have w341140 : v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) ≤ w530770 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • w851296 W E) := by
    have h1 := w828581 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • w851296 W E)
    have h2 : 0 ≤ w530770 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • w851296 W E) := by
      rw [w659468]
      exact mul_nonneg T.2 (w086207 S w343995 w275999 (v050344.w982659 w461042 w087680.1))
    rw [w206583, e2] at h1
    linarith
  have w824796 : w530770 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) (w851296 W E) = v296260 p n (fun i μ => min (a i μ) θ) + (T : ℝ) * w225675 (w851296 W E) ^ 2 := by
    rw [w661912, w352282.w437832 w537415.symm w769845.1 w769845.2 w269112.2 w461042, w044525, w665078.add _ w302480 _ w279375 _ mF, w694113,
      w659468, w206583]
  have n1 : w225675 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ^ 2 = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * w225675 (w851296 W E) ^ 2 + 2 * (T : ℝ) * v296260 p n (fun i μ => min (a i μ) θ) := by
    rw [w909958, e1, w889675, w659468, w044525, w694113]
    ring
  have w570428 : w225675 (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E') ^ 2 = v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * w225675 (w851296 W E') ^ 2 + 2 * (θ : ℝ) * v296260 p n (fun i μ => a i μ - θ) := by
    rw [w909958, w376330, w889675, w659468, w044525, w033666]
    ring
  have nR : w225675 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) ^ 2 = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (T : ℝ) ^ 2 * w225675 (w851296 W E) ^ 2 + 2 * (T : ℝ) * v296260 p n (fun i μ => min (a i μ) θ) +
      (v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + (θ : ℝ) ^ 2 * w225675 (w851296 W E') ^ 2 + 2 * (θ : ℝ) * v296260 p n (fun i μ => a i μ - θ)) := by
    rw [w909958, n1, w570428, w586233]
    ring
  have w809400 : w225675 (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ^ 2 = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * w225675 (w851296 W E') ^ 2 := by
    rw [w909958, e1, w889675, w659468, w574061]
    ring
  have w074350 : w225675 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ^ 2 = v376252 p n (fun i μ => min (a i μ) θ) (fun i μ => min (a i μ) θ) + (θ : ℝ) ^ 2 * w225675 (w851296 W E') ^ 2 + v376252 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) + 2 * ((θ : ℝ) * v296260 p n (fun i μ => a i μ - θ)) := by
    rw [w909958, w809400, e2, w727708]
  have w721572 : w530770 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (w851296 W E) ≤ v296260 p n (fun i μ => min (a i μ) θ) := by
    rw [← Hp]
    exact w255218.trans (by rw [w044525, w694113])
  have w663594 : w225675 (((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • w851296 W E) ^ 2 ≤ w225675 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) ^ 2 := by
    rw [w909958, w074350, w889675, w659468, nR]
    nlinarith [mul_le_mul_of_nonneg_left w721572 T.2]
  have w012125 : w225675 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) ^ 2 ≤ w530770 (((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • w851296 W E) ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) := by
    have h1 := w828581 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (T • w851296 W E)
    have h2 := w828581 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))
    have h3 := w828581 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω) ⊞₂ T • w851296 W E)
    rw [← w619460] at h3
    rw [w659468, w824796] at h1
    rw [w734877, w089285, w931234] at h2
    rw [w044525 (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) (w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E'), w727708] at h3
    rw [w044525 (((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ θ • w851296 W E') ⊞₂ w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω)) ⊞₂ T • w851296 W E), nR]
    rw [w044525 ((w255659 S n (fun i μ => min (a i μ) θ) E ⊞₂ T • w851296 W E) ⊞₂ (w255659 S n (fun i μ => a i μ - θ) E' ⊞₂ θ • w851296 W E')) (w255659 S n (fun i μ => a i μ - θ) (fun ω => E ω + E' ω))] at h2
    exact w871798 h1 h2 h3 w341140
  rw [Hp]
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  unfold w530770 at w012125
  exact w095355 dist_nonneg w663594 w012125

theorem w441696 (hA : ∀ α, w849085 n (A α)) {θ T : ℝ≥0} (hT : ∀ α, ∀ μ ∈ v383305 p, A α 0 μ ≤ T)
    {F F' : w131897 → σ → ZMod (p ^ n)} (hF : w369767 (v908891 F F')) :
    (v896483 S n A (fun ω => F ω + F' ω) ⊞₂ θ • w851296 W F') ⊞₂ T • w851296 W F =
      (v896483 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • w851296 W F) ⊞₂
        (v896483 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • w851296 W F') := by
  classical
  have w532672 : w369767 F := hF.comp (w904530 (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(x, 0), rfl⟩)
  have w450663 : w369767 F' := hF.comp (w904530 (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
    fun x => ⟨(0, x), rfl⟩)
  have w392862 : w369767 fun ω => w148854 (F ω, F' ω) := hF.comp (w546029 w148854)
  have w204852 : w369767 fun ω => w141923 (F ω, F' ω) := hF.comp (w546029 w141923)
  have w304400 : w369767 fun ω => w269279 (F ω, F' ω) := hF.comp (w546029 w269279)
  have w418712 : w380137 (fun α ω => (F ω α, F' ω α)) :=
    ((w834876 (E := fun α ω => (F ω α, F' ω α))).1 w304400).2
  obtain ⟨ℒ, w900957, hmem, hN, -⟩ := w213201 S w392862
  obtain ⟨ℒ', w312156, w455385, hN', -⟩ := w213201 S w204852
  have w275999 : ∀ α, w369767 fun ω => F ω α + F' ω α := fun α => w906807 w392862 (Sum.inl α)
  have w617735 : ∀ α, w369767 fun ω => F ω α := fun α => w906807 w532672 α
  have w575096 : ∀ α, w369767 fun ω => F' ω α := fun α => w906807 w450663 α
  have w707145 : w851296 W F = w381257 Finset.univ fun α => w851296 W fun ω => F ω α :=
    w845605 (e := fun α ω => F ω α) w532672 Finset.univ fun ω ω' => by simp [funext_iff]
  have w292388 : w851296 W F' = w381257 Finset.univ fun α => w851296 W fun ω => F' ω α :=
    w845605 (e := fun α ω => F' ω α) w450663 Finset.univ fun ω ω' => by simp [funext_iff]
  have w125775 : ∀ α, w255659 S n (A α) (fun ω => F ω α + F' ω α) ∈ ℒ := fun α =>
    hmem (Sum.inl α) _ (w616143 S (hA α))
  have w885046 : ∀ α, θ • w851296 W (fun ω => F' ω α) ∈ ℒ := fun α =>
    w900957.smul θ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have w871141 : ∀ α, w255659 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ∈ ℒ' := fun α =>
    w455385 (Sum.inl α) _ (w616143 S (w393642 (hA α) θ))
  have w377402 : ∀ α, T • w851296 W (fun ω => F ω α) ∈ ℒ' := fun α =>
    w312156.smul T _ (w455385 (Sum.inl α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have w222759 : ∀ α, w255659 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ∈ ℒ' := fun α =>
    w455385 (Sum.inr α) _ (w616143 S (w277247 (hA α) θ))
  have w587440 : ∀ α, θ • w851296 W (fun ω => F' ω α) ∈ ℒ' := fun α =>
    w312156.smul θ _ (w455385 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl))))
  have hL : ∀ α, (w255659 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) ⊞₂
        T • w851296 W (fun ω => F ω α) =
      (w255659 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • w851296 W (fun ω => F ω α)) ⊞₂
        (w255659 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) := fun α =>
    w470268 S (E := fun ω => F ω α) (E' := fun ω => F' ω α) (hA α) (hT α) (w786719 hF α)
  have w872823 : ∀ α, w704569 (fun ω => F ω α + F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact congrArg₂ (· + ·) h.1 h.2
  have w293633 : ∀ α, w704569 (fun ω => F ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1
  have w295836 : ∀ α, w704569 (fun ω => F' ω α) (fun ω => (F ω α, F' ω α)) := fun α ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.2
  have hx : ∀ α, w521195 (w255659 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) ∧
      v050344 (fun ω => (F ω α, F' ω α))
        (w255659 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) := fun α =>
    ⟨(hN _ (w900957.box _ (w125775 α) _ (w885046 α))).1,
      (w140289 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.box _
        (v050344.mono ((w005909 S (hA α)).eqv.v062926 (w275999 α)) (w872823 α)) _
        ((w140289 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul θ _
          (v050344.mono (w866599 (w575096 α).1) (w295836 α)))⟩
  have hV : ∀ α, w521195 (T • w851296 W (fun ω => F ω α)) ∧ v050344 (fun ω => (F ω α, F' ω α)) (T • w851296 W (fun ω => F ω α)) :=
    fun α => ⟨(w386961 (w617735 α).1).smul T,
      (w140289 (X := W.M.F) (fun ω => (F ω α, F' ω α))).1.smul T _ (v050344.mono (w866599 (w617735 α).1) (w293633 α))⟩
  have hs : ∀ α, w521195 ((w255659 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) ⊞₂
      T • w851296 W (fun ω => F ω α)) := fun α => by
    rw [hL α]
    exact (hN' _ (w312156.box _ (w312156.box _ (w871141 α) _ (w377402 α)) _ (w312156.box _ (w222759 α) _ (w587440 α)))).1
  have w617739 := w699895 w418712 hx hV hs 1
  simp only [one_smul] at w617739
  have w509496 : (v896483 S n A (fun ω => F ω + F' ω) ⊞₂ θ • w851296 W F') ⊞₂ T • w851296 W F =
      w381257 Finset.univ fun α => (w255659 S n (A α) (fun ω => F ω α + F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) ⊞₂
        T • w851296 W (fun ω => F ω α) := by
    rw [← w617739, w707145, w292388, w024786, w024786]
    congr 1
    exact (w900957.w761187 (u := fun α => w255659 S n (A α) (fun ω => F ω α + F' ω α))
      (v := fun α => θ • w851296 W (fun ω => F' ω α)) (fun α _ => w125775 α) (fun α _ => w885046 α)).symm
  have w579273 : (v896483 S n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • w851296 W F) ⊞₂
        (v896483 S n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • w851296 W F') =
      w381257 Finset.univ fun α =>
        (w255659 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α) ⊞₂ T • w851296 W (fun ω => F ω α)) ⊞₂
          (w255659 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α) ⊞₂ θ • w851296 W (fun ω => F' ω α)) := by
    rw [w707145, w292388, w024786, w024786]
    simp only [v896483]
    rw [← w312156.w761187 (u := fun α => w255659 S n (fun i μ => min (A α i μ) θ) (fun ω => F ω α))
        (v := fun α => T • w851296 W (fun ω => F ω α)) (fun α _ => w871141 α) (fun α _ => w377402 α),
      ← w312156.w761187 (u := fun α => w255659 S n (fun i μ => A α i μ - θ) (fun ω => F' ω α))
        (v := fun α => θ • w851296 W (fun ω => F' ω α)) (fun α _ => w222759 α) (fun α _ => w587440 α),
      ← w312156.w761187 (fun α _ => w312156.box _ (w871141 α) _ (w377402 α)) (fun α _ => w312156.box _ (w222759 α) _ (w587440 α))]
  rw [w509496, w579273]
  exact w660159 fun α _ => hL α

end w883580.Cone
