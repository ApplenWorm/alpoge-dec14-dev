import P.M80438
import P.M77392
import P.M11057

set_option autoImplicit false
noncomputable section
namespace w399838.M.w615762
open w581521 w581521.w397618 w581521.w397618.w534253 Matrix MvPolynomial w060607 K
open w933418 (w940399 v159054)
open K.P (w214441 v224196)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def v667774 (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem w504751 {α β : Type} [v405338 ℂ α] [v405338 ℂ β] {a : α} {b : β} (h : w816339 ℂ R a b) (l : R ≤ R') : w816339 ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨w172116 h.1 l, h.2⟩

theorem w195577 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem w979956 {α : Type} [v405338 ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : w816339 ℂ R a w) (i : κ) : w816339 ℂ R a (w i) := fun _ => h (i, ())
theorem w259493 {α : Type} [v405338 ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, w816339 ℂ R a (u i)) (h' : ∀ i, w816339 ℂ R a (v i)) :
    w816339 ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem v761359 [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : w758404 F) (b : w524132 R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (w570428 : Fintype.card κ' ≤ R) (w074350 : n ≤ R) (w809400 : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : v071449 R P) (p' : v071449 R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : w816339 ℂ R' w w') (h' : w816339 ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : w816339 ℂ (F R') w c := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : w219439 (w407511 b) (Fintype.card κ') 0 := ⟨w570428⟩
  have : w219439 (w407511 b) n 0 := ⟨w074350⟩
  have : w219439 (w407511 b) k 0 := ⟨w809400⟩
  have := v921748.w130823 (s := w407511 b) p
  have := v921748.w130823 (s := w407511 b) p'
  have q : w704041 ℂ ((w407511 b).v836415 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := v132842 (w407511 b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((w214441 1 R).trans l)) ((w294069 b _).trans l) ((w294069 b _).trans l) w (w', δ) c (Sum.rec h h')
    (w272860 (K.P.mono q ((w102175 b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : w524132 R) (w570428 : Fintype.card κ' ≤ R) (w074350 : Fintype.card ρ ≤ R) (w809400 : Fintype.card ρ' ≤ R) (g : w671894 R G) (y : w671894 R Y)
include b w570428 w074350 w809400 g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem v233583 (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ v667774 ι w p.1 ∧ v667774 ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ v667774 ι w p.1 ∧ v667774 ι' w' p.2}.Countable) : w816339 ℂ (A 3 R) w w' := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : w219439 (w407511 b) (Fintype.card κ') 0 := ⟨w570428⟩
  have : w219439 (w407511 b) (Fintype.card ρ) 0 := ⟨w074350⟩
  have : w219439 (w407511 b) (Fintype.card ρ') 0 := ⟨w809400⟩
  have := (w673381.v376620 (s := w407511 b) g).comp
  have := (w673381.v376620 (s := w407511 b) y).comp
  have d : w671894 (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ v667774 ι q.1 p.1 ∧ v667774 ι' q.2 p.2 := by
    unfold v667774
    exact w078961 b
  exact ((v783589.w180934 _ _ (A 1 R) (le_trans b (w214441 1 R)) (w294069 b _) (w294069 b _) _ d () w w' h).2 c).1

theorem w446696 {θ : ρ' → ℂ} (w586492 : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ v667774 ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → v667774 ι' w (s • θ) → w = w') : w436018 ℂ (A 4 R) w' := by
  have : w219439 (w407511 b) (Fintype.card κ') 0 := ⟨w570428⟩
  obtain ⟨p, w586492⟩ := w586492
  refine v783589.w761550.1 (Empty → ℂ) _ (A 3 R) (le_trans b (w214441 3 R)) ((w294069 b _).trans (w195577 (by omega) R))
    ((w294069 b _).trans (w195577 (by omega) R)) 0 w' (fun j => j.1.elim) (v233583 b w570428 w074350 w809400 g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, w586492, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : w534253} {m m' : T.w558391} {f : T.R}
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.w377051 h.2.2.2.2.2 l⟩
theorem w992750 (h : w618418 m R) (l : R ≤ R') : w618418 m R' := ⟨w249396 h.1 l, fun I => (h.2 I).imp fun _ k => ⟨w172116 k.1 l, k.2⟩⟩
theorem w657114 (h : v785579 m R f) (l : R ≤ R') : v785579 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨w172116 k.1 l, k.2⟩, h.2.2.2⟩
theorem w133477 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.w231077 g⁻¹ f, inv_smul_smul]
theorem w729132 (m : T.w558391) (t : ℂˣ) (x : T.X) (i : m.κ) : w594299 m (t • x) i = t * w594299 m x i := (m.w617143 i t x).trans (by rw [pow_one, w594299])
theorem v825352 (m : T.w558391) (x : T.X) : ∃ I, w594299 m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.w729444 x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem w225675 {x : T.X} {l : m.κ} (h : w594299 m x l ≠ 0) : w594299 m ((Units.mk0 _ h)⁻¹ • x) = fun i => w594299 m x i / w594299 m x l :=
  funext fun i => by rw [w729132, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem w402437 {x : T.X} {l : m.κ} (t : ℂˣ) (h : w594299 m x l = 1) : w594299 m x = fun i => w594299 m (t • x) i / w594299 m (t • x) l :=
  funext fun i => by rw [w729132, w729132, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem w992355 (h : w467740 m R f) : ∃ P : MvPolynomial m.κ ℂ, v071449 R P ∧ ∀ x, T.ev x f = eval (w594299 m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap w340002 ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.w174985 _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem w059429 {x x' : T.X} (h : w594299 m x' = w594299 m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem v958399 {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, w594299 m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, v667774 ι (w594299 m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → v667774 ι (w594299 m x) (s • θ x') → ∃ t : ℂˣ, w594299 m (t • x) = w594299 m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := v825352 m x
  obtain ⟨I', w674330, -⟩ := v825352 m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, w594299 m x' i = s x' * μ ^ (a + 1) / s x * w594299 m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ w674330)), funext fun i => (w729132 ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : w265480 F)
include g
theorem w020604 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (w195577 h x).trans (g.le x)
theorem v817048 (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ w733626 F R := Function.monotone_iterate_of_id_le (w020604 g 0) h R

theorem v563462 (r1 : w758404 F) (de : w951829 F) (can : T.w878729) (h : w618418 m R) (h' : w618418 m' R) {ξ : T.X} (ge : v893965 ξ) (γ : T.G)
    (w022064 : ∀ l, w594299 m' (γ • ξ) l ≠ 0 → w816339 ℂ R (w594299 m ξ) fun i => w594299 m' (γ • ξ) i / w594299 m' (γ • ξ) l) (j : m'.κ) :
    w816339 ℂ (F (F (F R))) (w594299 m ξ) (w594299 m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, w271445⟩ := v825352 m ξ
  obtain ⟨I', w674330, w630743⟩ := v825352 m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have w541791 : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.w101846 _).2 ⟨1, _, _, m.w617143 (I b.succ), m.w617143 (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.w101846 _).2 ⟨1, _, _, m'.w617143 (I' b.succ), m'.w617143 (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.w101846 _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.w617143 (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.w617143 (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = w594299 m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.w907786 t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, w594299]
  have e2 : T.ev (γ • ξ) (m'.J I') = w594299 m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.w907786 u) := by
    rw [← w133477, ← he, ← w541791, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, w541791, w541791], map_mul, map_pow, w541791,
      map_mul, map_pow, he, w133477, w594299]
  obtain ⟨P, p1, p2⟩ := w992355 (h.2 I)
  obtain ⟨P', w087246, w105579⟩ := w992355 (h'.2 I')
  have w694113 := (w105579 _).symm.trans (v169275.P.w689833 I' (Units.mk0 _ w674330)⁻¹ (γ • ξ))
  rw [w225675 w674330, Units.val_inv_eq_inv_val, Units.val_mk0] at w694113
  have l1 : R ≤ F R := w020604 g 0 R
  have w079641 : F R ≤ F (F R) := w020604 g 0 _
  have d := de T m (F R) (w249396 h.1 l1) ξ e t u ge he (w259493
    (fun b' => w504751 (w621070 b h.1.2.1 (w913296 (v224196 b) (I b'.succ)) (w913296 (v224196 b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (w020604 g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, w133477, w133477]; exact w979956 (w504751 (w022064 _ w674330) l1) (I' b'.succ))
  have v0 : e (T.w907786 t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ w271445)
  refine v761359 r1 b ((w020604 g 1 R).trans w079641) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 w087246 (w504751 (w022064 _ w674330) (l1.trans w079641)) d (I 0) j
    (mul_ne_zero (w694113.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero w674330)) w630743)) (pow_ne_zero _ i0)) ?_
  simp only [w694113, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : w063846} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem w354353 (y : w295602 D.n ℝ) : v159054 (β * α) y = v159054 β (v159054 α y) := by
  rw [v159054, v159054, v159054, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem w221738 (y : w295602 D.n ℝ) : v159054 (D' := D) 1 y = y := by simp [v159054]
theorem w110854 (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (w354353 y) (h'.2 _ (h.2 y k))⟩
theorem v182749 (h : D.Hom D' α) : w271790 D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : w508236 D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : w508236 D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.v804134 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem w069986 {T : w534253} (o : w057085 T D) {d : ℕ} (h : w940399 D D' d α) {y : w295602 D'.n ℝ} (k : y ∈ D'.X) : ∃ x, v159054 α (o.pr x) = y := by
  obtain ⟨-, -, β, w747348, -, w583709, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (w747348.2 y k)
  exact ⟨x, by rw [e]; exact (w354353 y).symm.trans (w583709 ▸ w221738 y)⟩
theorem w305910 {T : w534253} (o : w057085 T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev w109557 : w063846 := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem w509314 (b : w524132 R) : w224615 w109557 R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : w911996}
theorem v749107 (N : w451509 F S) {D : w063846} {M : ℕ} {y : w295602 D.n ℝ} (s : w224615 D R) (l : v080436 M R) (c : D.w296332 y) (a : w436018 ℝ R y) :
    ∃ G : (Fin ((S.C w109557).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, w671894 (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : w295602 w109557.n ℝ, w343542 (0 : Matrix (Fin D.n) (Fin w109557.n) ℚ) *ᵥ u + y = y := fun u => by simp [w343542]
  refine ⟨_, N.w779923 w109557 D 0 y M M R (w509314 s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn w109557.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem w468644 (g : w265480 F) (N : w451509 F S) : w853321 (w733626 F) S := fun D M R y s l c a i j => by
  have b : w524132 (F R) := le_trans s.1 (w020604 g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact w031921 ((v224196 b).trans (v817048 g 1))
  obtain ⟨G, g1, g2, w731638⟩ := v749107 N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine w758391 (w446696 b n ((Fintype.card_fin _).trans_le (N.nm w109557 M R (w509314 s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 w731638
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ w247127 r => funext fun k => ?_) (i, ())) ((w020604 g 4 _).trans (v817048 g 2))
  have := r () k j
  simp only [w247127, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem w099518 (g : w265480 F) (N : w451509 F S) (r1 : w758404 F) (no : w273120 F) (en : w530540 F) (de : w951829 F) : w342847 (w733626 F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.w644741
  obtain ⟨ι, v1, v2⟩ := v958399 (θ := fun x => (S.C D').θ M (v159054 α (o.pr x))) e v
  have l1 : R ≤ F R := w020604 g 0 R
  have b : w524132 (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', w517423, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.w644741
    obtain ⟨ι', w247127, w187560⟩ := v958399 (θ := fun x => (S.C D'').θ M' (v159054 β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', w747348, -, w583709, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := w110854 w747348 (eq ▸ w110854 k hk'.2.1)
      rwa [Matrix.mul_assoc, w583709, Matrix.mul_one] at this
    have mv : ∀ x, w343542 η *ᵥ v159054 α (o.pr x) + 0 = v159054 β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← w354353, ← eq, w354353]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have w079641 : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (w020604 g 0) j R
    refine w657114 ((en T m (F^[5] R) (w249396 ms.1 (w079641 5)) _).1 ξ ge ?_) (v817048 g 6)
    rw [w133477]
    refine v563462 g r1 de o.can.1 (w992750 ms (w079641 2)) (w992750 ms' (w079641 2)) ge γ (fun l w702372 => w504751
      (v233583 b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' w517423).r)
        (N.w779923 D' D'' η 0 M M' R s' s'' lv w517423 sq (fun _ => w031921 (v224196 s'.1)) (v182749 ho)) (w249396 ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, w225675 w702372⟩, div_self w702372, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => w594299 m' (γ • δ • ξ) i / w594299 m' (γ • δ • ξ) l).mono ?_)) (w020604 g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := w247127 ((Units.mk0 _ w702372)⁻¹ • γ • ξ)
      rw [w225675 w702372, w305910, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := w069986 o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := w187560 x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := w059429 ht.symm
      refine ⟨δ, ((w402437 t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.w067924, T.w067924, w729132, w729132, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := w069986 o hk c.1
    obtain ⟨I, i0, -⟩ := v825352 m x
    obtain ⟨G, g1, g2, w731638⟩ := v749107 N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [w305910], fun j => w758391 (w446696 b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm w109557 M R (w509314 s'.1) lv).r) n g1 (w249396 ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 w731638
      ⟨⟨_, rfl⟩, (congrFun (w225675 i0) _).trans (div_self i0), by simpa only [w305910] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((w020604 g 4 _).trans (v817048 g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [w225675 i0, w402437 t x1, ht]

end w399838.M.w615762
