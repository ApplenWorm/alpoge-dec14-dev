import P.M85523
import P.M37443
import P.M17130

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.U.w542701
open w581521 w581521.w234091.w544874 Matrix MvPolynomial Function
open w810138 (w478944)
open w810138.F (w357546)
variable {D E E' : w063846} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem w215508 (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem w928543 (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w215508, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem v477196 {v : Fin j → κ → ℂ} (h : ∀ i, w478944 (u i) (v i)) : w478944 (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem v452872 [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : w810138.F.v827334 X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ w942810, w810138.F.v827334 Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) w942810 := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.w344779 _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [w215508 fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (w215508 (fun i => θ (π z i)) c i), w406886.w145791 q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, w928543 (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem w335257 [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := w234091.w330145.w086941 q
  obtain ⟨ι', _, c', a', h'⟩ := w234091.w330145.w086941 r
  obtain ⟨H, k, e⟩ := w234091.w330145.w822040 (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def w283160 {R : Type} (p : Fin j → w295602 D.n R) : w295602 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def w353565 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (w283160 e x) *ᵥ w283160 e y = w283160 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, w283160 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = w283160 e fun _ => D.y₀
def v458770 (θ : w295602 D.n ℝ → κ → ℂ) (z : w295602 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem w327368 {R : Type} (p : Fin j → w295602 D.n R) (i a) : w283160 e p (e (i, a)) = p i a := by simp [w283160]
theorem w033291 {R : Type} (z : w295602 E.n R) : ∃ p, z = w283160 e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [w283160]⟩
theorem w410834 (θ : w295602 D.n ℝ → κ → ℂ) (p) : v458770 e θ (w283160 e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [v458770, w327368]
theorem w353565.c (h : w353565 e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, w283160 e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [w327368]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : w148367 n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, w327368] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.w611040, zero_mulVec]; rfl)
def v015092 : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem w650165 {R : Type} (p : Fin (j + 1) → w295602 D.n R) : w283160 e' p = w426023 ((v015092 e).trans e') (p 0) (w283160 e (Fin.tail p)) :=
  w781746 ((v015092 e).trans e') (fun _ => by rw [w932835]; exact w327368 _ _ _ _) fun _ => by rw [w932835]; exact w327368 _ _ _ _
theorem w457758 {R : Type} (x : w295602 D.n R) (p) : w426023 ((v015092 e).trans e') x (w283160 e p) = w283160 e' (Fin.cons x p) := (w650165 e e' (Fin.cons x p)).symm
variable {e e'}
theorem w353565.w938532 (h : w353565 e) : w234091.w028215 ((v015092 e).trans e') ↔ w353565 e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [w650165 e, w650165 e, w650165 e, w936440 k, h.1]; rfl
  · rw [w650165 e, w719340 k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [w650165 e, w906657 k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := w133794 ((v015092 e).trans e') y
    obtain ⟨p, rfl⟩ := w033291 e x'
    obtain ⟨q, rfl⟩ := w033291 e y'
    rw [toLin'_apply, toLin'_apply, w083674, w150287, w005883, w457758, w457758, k.1, w650165 e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := w033291 e x'
    rw [w005883, w457758, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, w650165 e, h.2.2]; rfl
end
theorem w857491 (D : w063846) (j : ℕ) : ∃ (E : w063846) (e : Fin j × Fin D.n ≃ Fin E.n), w353565 e := by
  induction j with
  | zero =>
    have m : (0 : w295602 0 ℝ) ∈ w715738 ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := v592540 D E
    exact ⟨E', (v015092 e).symm.trans ε, h.w938532.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {k M : ℕ} (w894543 : 3 ∣ M)
include ch cn lv w894543
theorem v308409 (w338389 : ∀ m f, D.w387038 M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : w063846) (e : Fin j × Fin D.n ≃ Fin E.n), w353565 e → (∀ i, ∀ g ∈ D.w414667, (fun z : w295602 E.n ℝ => g fun a => z (e (i, a))) ∈ E.w414667) ∧
      (∀ m f, E.w387038 M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (v458770 e θ z) P) ∧
      ∀ p q, w283160 e q ∈ w059429 (E.w499190 M) {w283160 e p} ↔ ∀ i, q i ∈ w059429 (D.w499190 M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [v458770, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := w857491 D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.w938532.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact w397338 h ch m
      | succ i => simpa [v015092] using w971959 h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := w406886.w597172 D.X E.X θ (v458770 e θ) (fun p q => f (w426023 ((v015092 e).trans e') p q)) m m
        (fun q hq => w338389 _ _ (w720207 h ch lv w894543 u cn hq)) fun p hp => b _ _ (w008843 h ch lv w894543 u cn hp)
      choose H h1 h2 using fun i => w335257 (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := w033291 e' z
      rw [w410834, w650165 e] at *
      rw [show f _ = _ from q _ ((w719340 h _ _).1 o).1 _ ((w719340 h _ _).1 o).2, map_sum]
      simp only [← h2, w410834, Fin.prod_univ_succ]; rfl
    · rw [w650165 e, w650165 e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (w005403 h lv w894543 γ).1 g
        rw [w055416, w584070] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (w005403 h lv w894543 _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [w055416, o, o']⟩
theorem w884758 (base : w006228) (w095070 : w288750) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : w353565 e) (W) :
    w234091.w056596 E M W ↔ w810138.F.v556251 E.X (w357546 (v458770 e θ)) W := by
  obtain ⟨k, w450000, w338389⟩ := B.full
  obtain ⟨a, b, c⟩ := v308409 ch cn lv w894543 (fun m f => (w338389 m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 w894543
    obtain ⟨T, hT, rfl⟩ := (w095070 E M _ Θ 𝒮 m0 w894543 A W).2 cl
    obtain ⟨l, -, w864189⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ w357546 (v458770 e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (w864189 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff w450000.ne']⟩
    choose! G hG w659517 using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => w659517 F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (v286093.w828154 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact w623046 (s := v458770 e θ) (fun d => w964983.P.w887782 ((w964983.P.w902096 E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.w499379 (d i)))
        fun _ _ => by simp [v458770]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := v286093.w688049 (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := w033291 e z
      obtain ⟨q, w⟩ := w033291 e (v089970 γ (w283160 e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := v477196 fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [w410834] at this ⊢
      rw [hs, w406886.w145791 hP, this, mul_zero]
theorem w938053 (base : w006228) (w095070 : w288750) (dq : w810138.w527224.w721935) (m0 : 0 < M) (C : D.v410370) {e : Fin j × Fin D.n ≃ Fin E.n} (h : w353565 e) :
    (∃ 𝒯, w810138.F.v827334 E.X (v458770 e (C.θ M)) 𝒯) ∧ w810138.F.w174506 (v458770 e (C.θ M)) w810138.F.w340002 E.X ∧
    (∀ W, w234091.w056596 E M W ↔ w810138.F.v556251 E.X (w357546 (v458770 e (C.θ M))) W) ∧
    ∀ p q, w283160 e q ∈ w059429 (E.w499190 M) {w283160 e p} ↔ ∀ i, q i ∈ w059429 (D.w499190 M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 w894543
  obtain ⟨k, -, w338389⟩ := B.full
  refine ⟨v452872 B.model (π := fun (z : w295602 E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [w327368]⟩,
    dq _ _ _ _ w810138.F.w340002 ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, w884758 ch cn lv w894543 base w095070 m0 B h,
    (v308409 ch cn lv w894543 (fun m f => (w338389 m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := w033291 e z
    simpa only [w327368] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := w033291 e x
    obtain ⟨a, b⟩ := C.ex M σ m0 w894543 (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨w283160 e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [w410834, map_prod]
    exact v477196 (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end w399838.U.w542701
