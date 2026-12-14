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
theorem w806102 (e : v879065 A) : 0 ≤ e.w570589 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem w920438 (e : v879065 A) (l) : ‖e.d l‖ ≤ e.w570589 := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem w540595 (e : v879065 A) (e' : v879065 B) : (e.mul e').w570589 = max e.w570589 e'.w570589 := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (w920438 e l).trans (le_max_left _ _),
    fun l => (w920438 e' l).trans (le_max_right _ _)⟩) ((w806102 e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => w920438 (e.mul e') (.inl l)) (w806102 _))
      (Real.iSup_le (fun l => w920438 (e.mul e') (.inr l)) (w806102 _)))
theorem w253751 {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, v879065 (A p)) : (v361912 e).w570589 ≤ ∑ p, (e
    p).w570589 := by
  have h0 : ∀ p, 0 ≤ (e p).w570589 := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).w570589 := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).w570589) (fun p _ => h0 p) (mem_univ l.1))
theorem w283652 (e : v879065 A) {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w570589 = t * e.w570589 := by
  simp only [w570589, v563462, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem w351101 (e : v879065 A) : e.v388146.w570589 = e.w570589 := by simp [w570589, v388146, w375664,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem w377123 (e : v879065 A) : e.v119115 e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem w712685 (e : v879065 A) : e.Loc e :=
  Loc.w757327 id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (w618816 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem w043850 {e e' : v879065 A} {f f' : v879065 B} (h : e.v119115 e') (h' : f.v119115 f') :
    (e.mul f).v119115 (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem w308255 {e e' : v879065 A} {f f' : v879065 B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    w118756 (w948785 hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (w948785 hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((w968454 (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [w974871, w974871]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem w671985.v419109 (e : v879065 A) : e.w671985 e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem w671985.trans {e e' e'' : v879065 A} (h : e.w671985 e') (h' : e'.w671985 e'') : e.w671985 e'' :=
    Relation.ReflTransGen.trans h h'
theorem w671985.w071958 {e e' : v879065 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.v764731 z ≤ e'.v764731 fun l => r l (z (h l))) : e.w671985 e' := by
  refine .single (w371529.2 ⟨hn, Loc.w757327 (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact w346333 _ fun l _ => w509897.v509008 (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem w671985.v663963 {e e' : v879065 A} (h : e.w671985 e') (f : B → A) : (e.v663963 f).w671985 (e'.v663963 f) :=
    h.lift (·.v663963 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem w671985.up {e e' : v879065 A} (h : e.w671985 e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).w671985 (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [w240276] using hw ω x x' h1 h2⟩).trans (.single (w371529.2 ⟨w377123 _, Loc.w757327 id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (w618816 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (w240276 e' c x).trans_le ((by linarith : e'.v764731 x + c ≤ e'.v764731 x + c').trans_eq
            (w240276 e' c' x).symm)⟩))
theorem w671985.mul {e e' : v879065 A} {f f' : v879065 B} (h : e.w671985 e') (h' : f.w671985 f') : (e.mul f).w671985
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨w043850 ho (w377123 f), w308255 hl
    (w712685 f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨w043850 (w377123 e') ho, w308255 (w712685 e') hl⟩)
theorem w671985.v388146 {e e' : v879065 A} (h : e.w671985 e') : e.v388146.w671985 e'.v388146 := h.lift (·.v388146) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg w375664 h).trans w411378) fun ⟨l', h⟩ => ⟨l', congrArg w375664 h⟩, K,
      w948785 hK w375664 id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem w671985.v563462 {e e' : v879065 A} (h : e.w671985 e') {t : ℝ} (ht : 0 ≤ t) : (e.v563462 t).w671985 (e'.v563462 t)
    := h.lift (·.v563462 t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      w948785 hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (w055817 e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (w055817 e₂ t x').symm)⟩

private theorem w447492 (e : v879065 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.v764731 x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = w344779 (φ x = ω)) : e.w712604 := by
  refine ⟨.single (w371529.2 ⟨fun l => .inl (hd l), Loc.w757327 (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (w618816 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [v764731, v425603]⟩),
    .single (w371529.2 ⟨fun _ => .inl rfl, Loc.w757327 (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (w618816 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [v764731, v425603]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, v425603])]
  · rw [hz () (by simp [hd, v425603])]

theorem w679324 : ((v425603 A).mul (v425603 B)).w712604 := w447492 _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [v764731]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, v425603])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = w344779 ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, v425603, w344779, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem w780931 {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (v361912 fun p => v425603 (A p)).w712604 := w447492 _ (fun _ => rfl) (fun _ => by simp [v764731, v361912,
             v425603])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = w344779 ((fun p => x ⟨p, ()⟩) = ω); simp only [v361912, v425603, w344779, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem w963598 : (v425603 A).v388146.w712604 := w447492 _ (fun _ => w411378) (fun _ => by
    simp [v764731, v388146, v425603]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem w967461 (t : ℝ) : ((v425603 A).v563462 t).w712604 := w447492 _ (fun _ => smul_zero t)
    (fun _ => by simp [v764731, v563462, v425603])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end v879065

theorem w264072 {s : ℝ} {t t' u u' : v879065 A} (h : t.w671985 t') (h' : u.w671985 u') : (v908891 s t u).w671985
    (v908891 s t' u') := (w167854 h h' _).up _
theorem w590455 {s : ℝ} {b b' : κ → v879065 A} {a a' : ι → v879065 A} (h : ∀ k, (b k).w671985 (b' k))
    (h' : ∀ i, (a i).w671985 (a' i)) (m : Matrix κ ι ℚ) : (w482381 s b a m).w671985 (w482381 s b' a' m) :=
        (w167854 (v879065.w958705 h) (v879065.w958705 h') _).up _
theorem w361295 (e : B ≃ A) (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ) :
    (w482381 s (fun k => (b k).v663963 e) (fun i => (a i).v663963 e) m).ex F G = (w482381 s b a m).ex F G
        := by
  unfold w482381
  rw [Fintype.card_congr e]
  congr 2
  refine w634353 s (v879065.w683382 b) (v879065.w683382 a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem w483122 (s G : ℝ) (t u : v879065 A) :
    (w482381 s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (v908891 s t u).ex F G := by
  convert w930260.w380113 F G (w517855 (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (w496478 (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem w465424 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (v908891 s (v879065.v425603 A) (v879065.v425603 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → v297605 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (w930260.v791575 A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.w844658 y = s := by
    rw [w119177 y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), w646768]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (w930260.v791575 A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [v908891, w930260.w079485, w930260.w380113 F G (b := w930260.v791575 A y), w930260.w668142 F G h0, w930260.w383758,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .w071958 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [w008458]; simp [v879065.v764731, v879065.v425603, w930260.v791575, w930260.v764731]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem w616342 (hF : F.w735106) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065
    A)
    (m : Matrix κ ι ℚ) : (w482381 (t * s) (fun k => (b k).v563462 t) (fun i => (a i).v563462 t) m).ex F
        (t * G) =
      (w482381 s b a m).ex F G := by
  rw [← w930260.w069271 F hF (w482381 s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : v297605) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (w482381 s b a m).w511638 y w c = (w482381 s b a m).w511638 y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : v297605) + !₂[0, t * s] = t • ((0 : v297605) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem w092781 (a : ι → v879065 A) : (v879065.w683382 a).v388146 = v879065.w683382 fun i => (a i).v388146 := by
  simp only [v879065.w683382, v879065.v388146]; congr 1; funext o; cases o <;> simp [v879065.w411378]
theorem w110623 {F F' : Flat} (h : w012116 F F') (s G : ℝ) (b : κ → v879065 A) (a : ι → v879065 A)
    (m : Matrix κ ι ℚ) : (w482381 s b a m).ex F' G =
      (w482381 s (fun i => (a i).v388146) (fun k => (b k).v388146) m.transpose).ex F G := by
  unfold w482381
  rw [w930260.w079485, w930260.w079485, w930260.w142602 h, w594142, w092781, w092781, w821707, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem w232972 {s R G : ℝ} (hs : 0 ≤ s) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).w570589 ≤ R) (ha : ∀ i, (a i).w570589 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (w482381 s b a m).ex F G ≤ ∑ k, ∑ i, (v908891 s (b k) (a i)).ex F G := w974714 F b a hs
        m hR (fun k l => (v879065.w920438 _ l).trans (hb k))
    (fun i l => (v879065.w920438 _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem w564593 (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, v879065 (𝒜 σ)) (t : R → ∀
    σ, v879065 (𝒜 σ))
    (hu : w023300 (𝒰 : Filter S) u) (ht : w023300 (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (v908891 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : w879198 C R, w180259 F 𝒰 s u t r ∧ r.w633124 := by
  refine w081569.w765089 hs hu ht
    (fun b a m => (w973788 𝒰 fun σ => (w081569.w767405 s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := w081569.w189414 hs hu ht hb b a m
  have h := w329950 𝒰 hB
  unfold w081569.w977758
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => w930260.w068577 F s _))]

theorem w180259.v122109 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)} {r :
    w879198 C R}
    (h : w180259 F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (v908891 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.v122109 ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : v879065 A), e.up 0 = e := fun e => by cases e; simp [v879065.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, w483122] at this
  exact this

theorem w180259.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, v879065 (𝒜 σ)} {t t' : R → ∀
    σ, v879065 (𝒜 σ)}
    {r : w879198 C R} (h : w180259 F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : w180259 F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact w930260.w380113 F s (w590455 (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (w590455 (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.v878620 {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem w180259.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜 σ)} {t : R → ∀ σ, v879065 (𝒜 σ)} {r :
    w879198 C R}
    (h : w180259 F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    w180259 F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.v878620 f) (Tag.v878620 g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem w180259.v388146 {F F' : Flat} (hm : w012116 F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, v879065 (𝒜
    σ)}
    {t : R → ∀ σ, v879065 (𝒜 σ)} {r : w879198 C R} (h : w180259 F 𝒰 s u t r) :
    w180259 F' 𝒰 s (fun k σ => (t k σ).v388146) (fun c σ => (u c σ).v388146) r.v388146 := by
  intro ι κ _ _ b a m
  rw [w141786.w703749]
  refine (h (Tag.v480196 ∘ a) (Tag.v480196 ∘ b) m.transpose).congr fun σ => ?_
  rw [w110623 hm]
  simp [Tag.v480196, w323304.w838632, v879065.v828228, mul_neg]

end w357961.v174784
