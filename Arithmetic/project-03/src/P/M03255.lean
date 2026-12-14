module

public import P.M11015
public import P.M10269
import P.M92030
import P.M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace v879065
section
set_option linter.unusedSectionVars false
theorem w806102 (e : v879065 A) : 0 ≤ e.w570589 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem w920438 (e : v879065 A) (l) : ‖e.d l‖ ≤ e.w570589 :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem w540595 (e : v879065 A) (e' : v879065 B) : (e.mul e').w570589 = max e.w570589 e'.w570589 := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.w806102)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.w920438 l), le_max_of_le_right (e'.w920438 l)]
  · exact Real.iSup_le (fun l => (e.mul e').w920438 (.inl l)) (w806102 _)
  · exact Real.iSup_le (fun l => (e.mul e').w920438 (.inr l)) (w806102 _)
theorem w253751 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, v879065 (A p)) : (v361912 e).w570589 ≤ ∑ p, (e p).w570589 := by
  have h0 (p) : 0 ≤ (e p).w570589 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem w283652 (e : v879065 A) {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w570589 = t * e.w570589 :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem w351101 (e : v879065 A) : e.v388146.w570589 = e.w570589 :=
  iSup_congr fun l => show ‖w375664 (e.d l)‖ = ‖e.d l‖ by simp [w375664, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem w671985.v419109 (e : v879065 A) : e.w671985 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem w671985.trans {e e' e'' : v879065 A} (h : e.w671985 e') (h' : e'.w671985 e'') : e.w671985 e'' := Relation.ReflTransGen.trans h h'
theorem w671985.w071958 {e e' : v879065 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.v764731 z ≤ e'.v764731 fun l => r l (z (h l))) : e.w671985 e' :=
  (Loc.w757327 _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (w346333 _ fun l _ => w509897.v509008 (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).w373349 hn
theorem w671985.v663963 {e e' : v879065 A} (h : e.w671985 e') (f : B → A) : (e.v663963 f).w671985 (e'.v663963 f) :=
  h.lift (v879065.v663963 · f) fun _ _ ho hl => ⟨ho, hl.v663963 f⟩
theorem w671985.up {e e' : v879065 A} (h : e.w671985 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).w671985 (e'.up c') :=
  (h.lift (v879065.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.v419109 e').up hc).w373349 (v119115.v419109 e'))
theorem w671985.mul {e e' : v879065 A} {f f' : v879065 B} (h : e.w671985 e') (h' : f.w671985 f') : (e.mul f).w671985 (e'.mul f') :=
  (h.lift (v879065.mul · f) fun _ _ ho hl => ⟨ho.mul (v119115.v419109 f), hl.mul (Loc.v419109 f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(v119115.v419109 e').mul ho, (Loc.v419109 e').mul hl⟩)
theorem w671985.v388146 {e e' : v879065 A} (h : e.w671985 e') : e.v388146.w671985 e'.v388146 :=
  h.lift v879065.v388146 fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg w375664 h).trans w411378)
    fun ⟨l', h⟩ => ⟨l', congrArg w375664 h⟩, hl.v388146⟩
theorem w671985.v563462 {e e' : v879065 A} (h : e.w671985 e') {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w671985 (e'.v563462 t) :=
  h.lift (v879065.v563462 · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.v563462 ht⟩

private theorem w447492 (e : v879065 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.v764731 x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = w344779 (φ x = ω)) : e.w712604 := by
  have hp (ω : A) (z) : (v425603 A).T ω z = w344779 (z () = ω) := (w184558 1).trans (mul_one _)
  have hp' (z) : (v425603 A).v764731 z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.w757327 (e' := v425603 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (w618816 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).w373349 fun l => Or.inl (hd l)
  · exact (Loc.w757327 (e := v425603 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (w618816 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).w373349 fun _ => Or.inl rfl

theorem w679324 : ((v425603 A).mul (v425603 B)).w712604 := by
  refine w447492 _ (by rintro (l | l) <;> rfl) (fun x => (w974871 ..).trans (by simp [v764731, v425603]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (w184558 1) (w184558 1)).trans ?_
  rw [mul_one, mul_one, ← w171781]
  exact congrArg w344779 (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem w780931 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (v361912 fun p => v425603 (A p)).w712604 := by
  refine w447492 _ (fun _ => rfl) (fun x => (w856518 ..).trans (by simp [v764731, v425603]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (w184558 1).trans (mul_one _)).trans ((w091010 _).symm.trans ?_)
  exact congrArg w344779 (propext funext_iff.symm)
theorem w963598 : (v425603 A).v388146.w712604 :=
  w447492 _ (fun _ => w411378) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (w184558 1).trans (mul_one _)
theorem w967461 (t : ℝ) : ((v425603 A).v563462 t).w712604 :=
  w447492 _ (fun _ => smul_zero t) (fun _ => (w055817 ..).trans (by simp [v764731, v425603]))
    (Equiv.funUnique Unit A) fun _ _ => (w184558 1).trans (mul_one _)
end
end v879065

theorem w264072 {s : ℝ} {t t' u u' : v879065 A} (h : t.w671985 t') (h' : u.w671985 u') : (v908891 s t u).w671985 (v908891 s t' u') :=
  (w167854 h h' _).up _
theorem w590455 {s : ℝ} {b b' : κ → v879065 A} {a a' : ι → v879065 A} (h : ∀ k, (b k).w671985 (b' k))
    (h' : ∀ i, (a i).w671985 (a' i)) (m : Matrix κ ι ℚ) : (w482381 s b a m).w671985 (w482381 s b' a' m) :=
  (w167854 (v879065.w958705 h) (v879065.w958705 h') _).up _
theorem w361295 (e : B ≃ A) (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ) :
    (w482381 s (fun k => (b k).v663963 e) (fun i => (a i).v663963 e) m).ex F G = (w482381 s b a m).ex F G := by
  classical
  refine congrArg (w930260.ex F G) (congrArg₂ w930260.up ?_ (by rw [Fintype.card_congr e]))
  refine w634353 s (v879065.w683382 b) (v879065.w683382 a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem w483122 (s G : ℝ) (t u : v879065 A) :
    (w482381 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (v908891 s t u).ex F G := by
  refine w930260.w380113 F G ?_ ?_
  · convert w517855 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert w496478 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem w465424 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (v908891 s (v879065.v425603 A) (v879065.v425603 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → v297605 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (w930260.v791575 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (w930260.v791575 A y).v764731 z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (v796793 s (v879065.v425603 A) (v879065.v425603 A) k).v764731 z = 0 :=
    (w008458 ..).trans (by simp [v879065.v764731, v879065.v425603])
  have h0 : (w930260.v791575 A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.w844658 y = s := by
    rw [w119177 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), w646768]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [v908891, w930260.w079485, w930260.w380113 F G (b := w930260.v791575 A y), w930260.ex, ite_eq_right h0, w930260.w383758, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem w616342 (hF : F.w735106) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065 A)
    (m : Matrix κ ι ℚ) : (w482381 (t * s) (fun k => (b k).v563462 t) (fun i => (a i).v563462 t) m).ex F (t * G) =
      (w482381 s b a m).ex F G := by
  refine Eq.trans (congrArg (w930260.ex F (t * G)) ?_) (w930260.w069271 F hF (w482381 s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (w482381 s b a m).w511638 y w c = (w482381 s b a m).w511638 y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : v297605) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem w092781 (a : ι → v879065 A) : (v879065.w683382 a).v388146 = v879065.w683382 fun i => (a i).v388146 := by
  simp only [v879065.v388146, v879065.w683382]
  congr 1
  funext o
  cases o
  exacts [v879065.w411378, rfl]
theorem w110623 {F F' : Flat} (h : w012116 F F') (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065 A)
    (m : Matrix κ ι ℚ) : (w482381 s b a m).ex F' G =
      (w482381 s (fun i => (a i).v388146) (fun k => (b k).v388146) m.transpose).ex F G := by
  classical
  rw [w482381, w482381, w930260.w079485, w930260.w079485, w930260.w142602 h, w594142, w821707, neg_neg, w092781, w092781]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem w232972 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).w570589 ≤ R) (ha : ∀ i, (a i).w570589 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (w482381 s b a m).ex F G ≤ ∑ k, ∑ i, (v908891 s (b k) (a i)).ex F G :=
  w974714 F b a hs m hR (fun k l => ((b k).w920438 l).trans (hb k))
    (fun i l => ((a i).w920438 l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem w564593 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, v879065 (𝒜 σ)) (t : R → ∀ σ, v879065 (𝒜 σ))
    (hu : w023300 (𝒰 : Filter S) u) (ht : w023300 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (v908891 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : w879198 C R, w180259 F 𝒰 s u t r ∧ r.w633124 := by
  refine w081569.w765089 hs hu ht (fun b a m => (w973788 𝒰 fun σ => (w081569.w767405 s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := w081569.w189414 hs hu ht hb b a m
  have h := w329950 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => w930260.w068577 ..)]

theorem w180259.v122109 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)} {r : w879198 C R}
    (h : w180259 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (v908891 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.v122109 ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [w483122, w978868]

theorem w180259.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, v879065 (𝒜 σ)} {t t' : R → ∀ σ, v879065 (𝒜 σ)}
    {r : w879198 C R} (h : w180259 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : w180259 F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact w930260.w380113 F s (w590455 (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (w590455 (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.v878620 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem w180259.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)} {r : w879198 C R}
    (h : w180259 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    w180259 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.v878620 f) (Tag.v878620 g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem w180259.v388146 {F F' : Flat} (hm : w012116 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)}
    {t : R → ∀ σ, v879065 (𝒜 σ)} {r : w879198 C R} (h : w180259 F 𝒰 s u t r) :
    w180259 F' 𝒰 s (fun k σ => (t k σ).v388146) (fun c σ => (u c σ).v388146) r.v388146 := by
  intro ι κ _ _ b a m
  rw [w141786.w703749]
  refine (h (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose).congr fun σ => ?_
  rw [w110623 hm]
  simp only [w323304.w838632, v879065.v828228, Function.comp, Tag.v480196, mul_neg, neg_neg]

end w357961.v174784
