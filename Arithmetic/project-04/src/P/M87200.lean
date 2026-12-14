import P.M24435
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w399838.K.P
open MvPolynomial Finset w060607 Complex
attribute [local irreducible] w857491

section
variable {K α β γ ι : Type} [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] {R R' : ℕ} {f : α → β} {T : w385834 K} {t : Finset ι}
theorem mono (h : w704041 K R f) (l : R ≤ R') : w704041 K R' f := fun j => (h j).imp fun _ k => ⟨w172116 k.1 l, k.2⟩
theorem w318824 {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (w172116 p l) (w172116 q l)
theorem w203570 {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem w377051 {S : T.W → α → Prop} (h : w108942 T R S) (l : R ≤ R') : w108942 T R' S := fun _ _ _ _ e => h _ _ _ _ (w318824 e l)
theorem co (h : w704041 K R f) (j) : w704041 K R fun a => v405338.e (K := K) (f a) j := fun _ => h j
theorem w791413 (h : ∀ j, w704041 K R fun a => v405338.e (K := K) (f a) j) : w704041 K R f := fun j => h j ()
theorem w393698 (l : 1 ≤ R) : w704041 K R fun a : α => a := fun j => ⟨X j, w913296 l j, fun _ => (eval_X _).symm⟩
theorem w220534 {b : β} (h : w436018 K R b) : w704041 K R fun _ : α => b := fun j => ⟨C _, w907492 (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : w704041 K R f) (k : w704041 K R g) : w108942 T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem v078602 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, w704041 K R (f i)) : w704041 K (w857491^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, w530893 c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : v811181 K α ≤ R)
include n
theorem v227210 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, w704041 K R (f i)) : w704041 K (w857491^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, w791833 n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : v811181 K β ≤ R) (l : 2 ≤ R) (h : w704041 K R f)
include n' l h
theorem v011456 : ∃ φ : MvPolynomial (v405338.ι K β) K → MvPolynomial (v405338.ι K α) K, ∀ P, (v071449 R P → v071449 (w857491^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨w012922 n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : w704041 K R g) : w704041 K (w857491^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := v011456 n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem w358484 {S : T.W → β → Prop} (k : w108942 T R S) : w108942 T (w857491^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := v011456 n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem v224196 {R : ℕ} (b : w524132 R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem w455305 (K : Type) [Field K] : w316072 K := fun α β _ _ _ b n n' => ⟨w393698 (v224196 b), fun j => w393698 (K := K) (α := α × β) (v224196 b) (Sum.inl j),
  fun j => w393698 (K := K) (α := α × β) (v224196 b) (Sum.inr j),
  fun _ => w220534, fun _ _ _ _ h k => mono (comp n n' (v224196 b) h k) (w461592 b), fun _ _ _ c h => ⟨mono (v078602 c h) (w461592 b),
    mono (v227210 n c h) (w461592 b)⟩, fun _ _ _ h k => w377051 (w358484 n n' (v224196 b) h k) (w461592 b)⟩

theorem w174985 {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : w123946 R z) : w123946 R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem w661304 {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : w123946 R (φ z)) : w123946 R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem w962425 {K : Type} [CommRing K] {R : ℕ} {z : K} (b : w524132 R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : w123946 R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := v224196 b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [v405338 ℝ α] {R : ℕ} (b : w524132 R)
include b
theorem w876758 {z : ℂ} (h : w123946 R z) : w436018 ℝ (w857491^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → w123946 (w857491^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := w722621 h (w962425 b 16 le_rfl u) (v224196 b)
    w467931 this (w174985 _ this) ((v224196 b).trans (w180749 4 R))
  refine w661304 ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem w761608 {P : MvPolynomial (v405338.ι ℝ α) ℂ} (h : v071449 R P) : w704041 ℝ (w857491^[8] R) fun a : α => eval (fun i => (v405338.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (v405338.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (w180749 _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [w876758 b (h.2 m) j, w031921 ((v224196 b).trans (w180749 _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : v811181 ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : w704041 ℝ R f) : ∃ P, v071449 (w857491^[12] R) P ∧ ∀ a, f a = eval (fun i => (v405338.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, v071449 R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ w174985 _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), w530893 (R := w857491^[8] R) ((v224196 b (k := 2)).trans (w180749 8 R)) fun j _ => w234773 n (k j)
    (w907492 (w962425 b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (v224196 b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (v405338.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (v405338.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem w752058 {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, w704041 ℝ R (f i)) :
    w704041 ℝ (w857491^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    w761608 (b.trans ((w180749 12 R).trans (w180749 8 _))) (w791833 (n.trans (w180749 12 R)) (c.trans (w180749 12 R)) p)
end
class w954241 (α : Type) [v405338 ℂ α] [v405338 ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, v405338.e (K := ℝ) (v405338.e (K := ℂ) x j) b = v405338.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, v405338.e (K := ℝ) (v405338.e (K := ℂ) x j) b = v405338.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [v405338 ℂ α] [v405338 ℝ α] [u : w954241 α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : w954241 ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : w954241 Unit := ⟨(·.elim), (·.elim)⟩
instance [v405338 ℂ β] [v405338 ℝ β] [v : w954241 β] : w954241 (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : w954241 (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : w954241 (Matrix σ τ α) := inferInstanceAs (w954241 (σ → τ → α))
variable (b : w524132 R) (n' : v811181 ℂ α ≤ R) (n : v811181 ℝ α ≤ R)
include b n n'
theorem w969425 {P : MvPolynomial (v405338.ι ℂ α) ℂ} (h : v071449 R P) : w704041 ℝ (w857491^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => v405338.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, w913296 (v224196 b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := w180749 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (w761608 (b.trans (l.trans (w180749 28 _))) (w012922 (n.trans l) (n'.trans l) ((v224196 b).trans l) q (w172116 h l)))
theorem v054026 [v405338 ℂ β] [v405338 ℝ β] [v : w954241 β] {f : α → β} (h : w704041 ℂ R f) : w704041 ℝ (w857491^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (w969425 b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (v405338.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem w412289 {S : α → Prop} (h : w671894 R S) : w580425 (w857491^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv w309952 (w857491^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (v405338.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := w309952) (co (w969425 b n' n p) c) (co (w969425 b n' n q) c) _ _ _ _ e (congrArg (v405338.e · c) r).le)
      (rel (T := w309952) (co (w969425 b n' n q) c) (co (w969425 b n' n p) c) _ _ _ _ e (congrArg (v405338.e · c) r).ge))
  exact ⟨k e, k (w203570 e)⟩
end
theorem w598115 {α : Type} [v405338 ℂ α] {R : ℕ} (b : w524132 R) (n' : v811181 ℂ α ≤ R) {S : α → Prop} (h : w671894 R S) : w497769 (w857491^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := w180749 8 R
  have k : v071449 (w857491^[4] (w857491^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := w530893 ((v224196 b (k := 2)).trans l)
    fun | true, _ => w172116 p l | false, _ => w234773 n' (w907492 (w511838 (by simpa using v224196 b (k := 1)) (v224196 b))) q (v224196 b)
  have := e _ _ k (w907492 (w031921 ((v224196 b).trans (w180749 12 R))))
  simpa [w884241, w864701, ev, add_neg_eq_zero] using this
theorem w620623 : w496632 := fun σ _ R S b n h => by
  have n' : v811181 ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨w377051 (w412289 (b.trans (w962675 R)) (n'.trans (w962675 R)) ((Fintype.card_prod σ (Fin 2)).trans_le (v904578 n (v224196 b (k := 2))))
    (w377051 h (w962675 R))) (w461592 (k := 49) b), w377051 (w598115 b n' h) (w461592 b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, v071449 R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem w214441 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem w897455 (w644784 : w403636) (w022064 : w210990) : w681475 := fun σ _ R U b n h => by
  classical
  have n' : v811181 ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have w669737 : w704041 ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => w393698 (K := ℂ) (α := Unit × (σ → ℂ)) (v224196 b) (Sum.inr j)
  have w156992 : ∀ i (c : ℤ), |c| ≤ 1 → w671894 (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => w377051 (rel (T := w864701) (co w669737 (i, ()))
    (w220534 fun _ => w511838 (u.trans (by exact_mod_cast v224196 b (k := 1))) (v224196 b))) (w214441 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (w644784 Unit (σ → ℂ) _ (b.trans (w214441 1 R)) (Nat.zero_le _) (n'.trans (w214441 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨w377051 (w358484
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (v224196 b) w669737 h) (w461592 b) _ _ _ _ e k.1,
      w156992 i 1 le_rfl _ _ _ _ e k.2.1, fun j o => w156992 j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (w214441 1 R).trans (w214441 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => w758391
      (w022064.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (w214441 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end w399838.K.P
