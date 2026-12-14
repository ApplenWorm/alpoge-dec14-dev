import P.M51856

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w234091.w330145
open Matrix Complex Set Filter Topology MvPolynomial Metric w581521.v568754
open w810138 (w478944)
variable {D D' E : w063846} {κ κ' : Type} {M k j : ℕ} {Λ : Subgroup (w473129 D.n)} {Λ' : Subgroup (w473129 D'.n)}

theorem w086941 [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
    (a : ι → Fin j → κ), ∀ x, eval x P = ∑ i, c i * ∏ l, x (a i l) := by
  have e : ∀ d : P.support, (Σ i, Fin (d.1 i)) ≃ Fin j := fun d => Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum]
    exact by_contra fun z => (mem_support_iff.1 d.2) (h.coeff_eq_zero z))
  refine ⟨P.support, inferInstance, fun d => P.coeff d, fun d l => ((e d).symm l).1, fun x => ?_⟩
  rw [eval_eq', ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun d _ => congrArg _ (((e d).symm.prod_comp fun p => x p.1).trans ?_).symm
  simp [Fintype.prod_sigma]
theorem w822040 {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → Fin j → κ) : ∃ H : MvPolynomial κ ℂ, H.IsHomogeneous j ∧
    ∀ x, eval x H = ∑ i, c i * ∏ l, x (a i l) :=
  ⟨∑ i, C (c i) * ∏ l, X (a i l), IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun l => X (a i l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _) _,
    fun x => by simp⟩
theorem w375114 [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖eval x P‖ ≤ C * ‖x‖ ^ j := by
  obtain ⟨ι, _, c, a, e⟩ := w086941 h
  refine ⟨∑ i, ‖c i‖ + 1, by positivity, fun x => ?_⟩
  rw [e, add_mul, Finset.sum_mul]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left ((show ∏ l, ‖x (a i l)‖ ≤ ∏ _l : Fin j, ‖x‖ by
    gcongr with l; exact norm_le_pi_norm x _).trans_eq (by simp)) (norm_nonneg _)
theorem w382937 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem w022064 {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (w277002 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 w277002 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem w269440 {ε A B p q C : ℝ} (c0 : 0 < C) (w277002 : 0 < B) (p0 : 0 ≤ p) (h : ε * (A * B) ≤ p * q) (hq : q ≤ C * B) :
    ε / C * A ≤ p := by
  rw [div_mul_eq_mul_div, div_le_iff₀ c0]
  exact le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hq p0]) w277002
theorem v477196 {x y : κ → ℂ} {g g' s : ℂ} (x0 : x ≠ 0) (w586492 : g ≠ 0) (s0 : s ≠ 0) (h : ∀ i, y i * g' = s * (x i * g)) :
    w478944 x y := by
  have : g' ≠ 0 := fun z => x0 (_root_.funext fun i => by simpa [z, s0, w586492] using (h i).symm)
  refine ⟨s * g / g', div_ne_zero (mul_ne_zero s0 w586492) this, _root_.funext fun i => ?_⟩
  show y i = s * g / g' * x i
  rw [div_mul_eq_mul_div, eq_div_iff this, h]
  ring
theorem w972899 {f : ℂ → κ → ℂ} (g : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ g 0)
    (w586492 : g 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * g t) 0 = s * (f 0 i * g 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv g 0 / g 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * g 0 + f 0 i * deriv g 0 = s * (f 0 i * g 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ w586492 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv g 0) w586492
theorem w082320 {y f} (a : D.w676963 y) (h : D.w750543 f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem w321856 {e : ℕ} (x : κ → ℂ) (i c : κ) : ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * x c ^ e := by
  simp [Fin.prod_univ_succ]

variable [Fintype κ] [Fintype κ'] {θ : w295602 D.n ℝ → κ → ℂ} {θ' : w295602 D'.n ℝ → κ' → ℂ}
theorem w644741 (B : w776886 D M Λ k θ) {e : ℕ} (e0 : 0 < e) : w776886 D M Λ (k * e) fun x (I : Fin e → κ) => ∏ l, θ x (I l) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 e0
  obtain ⟨w450000, m0, w894543, mm, w357546⟩ := B.w357546
  refine ⟨⟨mul_pos w450000 e0, m0, w894543, mm, fun I => ⟨w755863 (R := w457948 D) fun l _ => (w357546 (I l)).1, fun γ g y v => ?_⟩⟩,
    fun y u y' v ⟨s, s0, h⟩ => ?_, fun y a s h => ?_, fun x u => ?_⟩
  · have l : ∀ i, θ (v089970 γ y) i = _ * θ y i := fun i => (w357546 i).2 γ g y v
    simp only [l, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  · obtain ⟨c, c0, -⟩ := w382937 (w385314 B u)
    exact B.sep y u y' v (v477196 (w385314 B u) (pow_ne_zero e c0) s0 fun i => (w321856 _ i c).symm.trans
      ((congrFun h (Fin.cons i fun _ => c)).trans (congrArg (s * ·) (w321856 _ i c))))
  · obtain ⟨c, c0, -⟩ := w382937 (w385314 B (a.2.1 0 (mem_ball_self one_pos)))
    exact B.w729444 y a _ (w972899 (fun t => θ (y t) c ^ e) (fun i => w082320 a (w357546 i).1.1) ((w082320 a (w357546 c).1.1).pow e)
      (pow_ne_zero e c0) fun i => by simpa only [w321856] using h (Fin.cons i fun _ => c))
  obtain ⟨j, h, w271445, h1, h2, h3⟩ := B.w749805 x u
  obtain ⟨ι, _, c, a, n⟩ := w086941 h1
  obtain ⟨H, H1, H2⟩ := w822040 (fun I : Fin (e + 1) → ι => ∏ r, c (I r)) fun I l r => a (I r) l
  have w478572 : ∀ x : κ → ℂ, eval (fun I => ∏ l, x (I l)) H = eval x h ^ (e + 1) := fun x => by
    rw [H2, n, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, Finset.prod_comm]
  refine ⟨j, H, w271445, H1, (w478572 _).trans_ne (pow_ne_zero _ h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w _ => b.2.2 y v (w022064 e0.ne' ε0 (by positivity) (norm_nonneg _) ?_) (w385314 B v)⟩⟩
  obtain ⟨c, -, c1⟩ := w382937 (w385314 B v)
  rw [← norm_pow (eval _ _), ← w478572, pow_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j) ε0.le) w
  exact (pow_le_pow_left₀ (norm_nonneg _) c1 _).trans (le_of_eq_of_le (by simp)
    (norm_le_pi_norm (fun I : Fin (e + 1) → κ => ∏ l, θ y (I l)) fun _ => c))
theorem w857491 (B : w776886 D M Λ k θ) {x} (u : x ∈ D.X) : ∃ j, 0 < j ∧ ∀ n J, 0 < n → J = j * n → ∃ h : MvPolynomial κ ℂ,
    h.IsHomogeneous J ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X, ε * ‖θ y‖ ^ J ≤ ‖eval (θ y) h‖ → y ∈ w059429 Λ K := by
  obtain ⟨j, h, w271445, h1, h2, h3⟩ := B.w749805 x u
  refine ⟨j, w271445, ?_⟩
  rintro n _ n0 rfl
  exact ⟨h ^ n, h1.pow n, (map_pow _ h n).trans_ne (pow_ne_zero n h2), fun ε ε0 => (h3 _ (lt_min ε0 one_pos)).imp fun K b =>
    ⟨b.1, b.2.1, fun y v w => b.2.2 y v (w022064 n0.ne' ε0 (by positivity) (norm_nonneg _)
      (by rwa [map_pow, norm_pow, pow_mul] at w)) (w385314 B v)⟩⟩

def w071842 (E D : w063846) (p : Fin D.n → Fin E.n) : Prop :=
  ∀ z ∈ E.X, (fun i => z (p i)) ∈ D.X ∧ (fun i => E.co E.y₀ z (p i)) = D.co D.y₀ fun i => z (p i)
theorem w071842.w457948 {p} (h : w071842 E D p) {f} (a : f ∈ D.w414667) : (fun z => f fun i => z (p i)) ∈ w457948 E :=
  let ⟨⟨φ, a1, a2⟩, C, k, a3⟩ := a
  ⟨⟨fun ξ => φ fun i => ξ (p i), a1.comp (differentiable_pi.2 fun i => differentiable_apply (p i)).differentiableOn
    (forall_mem_image.2 fun z u => ⟨_, (h z u).1, (h z u).2.symm⟩), fun z u => (a2 _ (h z u).1).trans
      (congrArg φ (h z u).2.symm)⟩, |C|, k, fun z u => (a3 _ (h z u).1).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i =>
      norm_le_pi_norm z (p i))) k) (by positivity) (abs_nonneg C))⟩
theorem w071842.w729444 {p} (h : w071842 E D p) (B : w776886 D M Λ k θ) {z} (a : E.w676963 z) {s : ℂ} (hd : ∀ i,
    deriv (fun t => θ (fun i => z t (p i)) i) 0 = s * θ (fun i => z 0 (p i)) i) (i) :
    deriv (fun t => E.co E.y₀ (z t) (p i)) 0 = 0 := by
  have e := fun i t u => congrFun (h _ (a.2.1 t u)).2 i
  by_cases c : ∃ t ∈ ball (0 : ℂ) 1, (fun i => z t (p i)) ≠ fun i => z 0 (p i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) (e i))).trans (B.w729444 (fun t i => z t (p i))
      ⟨fun j => (a.1 (p j)).congr fun t u => (e j t u).symm, fun t u => (h _ (a.2.1 t u)).1, c⟩ s hd i)
  · exact (EventuallyEq.deriv_eq (mem_of_superset (ball_mem_nhds 0 one_pos) fun t u => (e i t u).trans
      (congrArg (D.co D.y₀ · i) (by_contra fun n => c ⟨t, u, n⟩)))).trans (deriv_const 0 (D.co D.y₀ (fun i => z 0 (p i)) i))

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem w556606 {R : Type} (x : w295602 D.n R) (x' : w295602 D'.n R) : (fun i => v780494 e x x' (e (.inl i))) = x :=
  _root_.funext fun i => by simp [v780494]
theorem w682564 {R : Type} (x : w295602 D.n R) (x' : w295602 D'.n R) : (fun i => v780494 e x x' (e (.inr i))) = x' :=
  _root_.funext fun i => by simp [v780494]
theorem w719374 (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) (z : w295602 E.n ℝ) : ∃ x x', z = v780494 e x x' :=
  ⟨fun i => z (e (.inl i)), fun i => z (e (.inr i)), _root_.funext (e.surjective.forall.2 (Sum.rec (fun i => by simp [v780494])
    fun i => by simp [v780494]))⟩
omit [Fintype κ] [Fintype κ'] in
theorem w829196 (x x') : w228768 e θ θ' (v780494 e x x') = fun p => θ x p.1 * θ' x' p.2 := _root_.funext fun p => by
  rw [w228768, w556606, w682564]
theorem w759613 (R : Type) [CommRing R] (A : w427199 D.n ℤ) (B : w427199 D'.n ℤ) :
    (w283160 e A B).map (Int.cast : ℤ → R) = w283160 e (A.map Int.cast) (B.map Int.cast) := by
  simp [w283160, submatrix_map, fromBlocks_map, ← submatrix_map, Matrix.map_zero _ Int.cast_zero]
theorem w114345 {γ : w473129 E.n} {a : w473129 D.n} {b : w473129 D'.n} (h : γ.1 = w283160 e a.1 b.1) (x x') :
    v089970 γ (v780494 e x x') = v780494 e (v089970 a x) (v089970 b x') := by
  rw [v089970, h, w759613, w283160, reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  exact congrArg (· ∘ e.symm) (congrArg₂ Sum.elim
    ((congrArg₂ (· + ·) (congrArg _ (w556606 x x')) (zero_mulVec _)).trans (add_zero _))
    ((congrArg₂ (· + ·) (zero_mulVec _) (congrArg _ (w682564 x x'))).trans (zero_add _)))
theorem v424999 (lp : w689893) (p : w028215 e) : (w071842 E D fun i => e (.inl i)) ∧ w071842 E D' fun i => e (.inr i) := by
  refine ⟨fun z u => ?_, fun z u => ?_⟩ <;> obtain ⟨x, x', rfl⟩ := w719374 e z <;> obtain ⟨a, b⟩ := (p.2.1 x x').1 u <;>
    simp only [((lp D D' E e p).2.2 x a x' b).1, w556606, w682564, a, b, and_self]
theorem v453658 (lp : w689893) (p : w028215 e) (w894543 : 3 ∣ M) (f : w049370 D M Λ) (f' : w049370 D' M Λ') : ∃ G, w049370 E M G ∧
    ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = w283160 e a.1 b.1 := by
  obtain ⟨l, c, -⟩ := lp D D' E e p
  choose g hg using c
  let φ : D.w499190 M × D'.w499190 M →* E.w499190 M := MonoidHom.mk' (fun q => ⟨g q.1 q.2, (l M _ w894543).2 ⟨_, q.1.2, _, q.2.2, hg _ _⟩⟩)
    fun q q' => Subtype.ext (Units.ext (by simp [hg, w283160, submatrix_mul_equiv, fromBlocks_multiply]))
  have s : Function.Surjective φ := fun γ => by
    obtain ⟨a, a1, b, w747348, h⟩ := (l M γ.1 w894543).1 γ.2
    exact ⟨(⟨a, a1⟩, ⟨b, w747348⟩), Subtype.ext (Units.ext ((hg a b).trans h.symm))⟩
  have : (((Λ.subgroupOf (D.w499190 M)).prod (Λ'.subgroupOf (D'.w499190 M))).map φ).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero (by
      rw [Subgroup.index_prod]
      exact mul_ne_zero f.2.index_ne_zero f'.2.index_ne_zero) (Subgroup.index_map_dvd _ s)⟩
  refine ⟨(((Λ.subgroupOf (D.w499190 M)).prod (Λ'.subgroupOf (D'.w499190 M))).map φ).map (E.w499190 M).subtype,
    ⟨Subgroup.map_subtype_le _, Subgroup.finiteIndex_of_le (Subgroup.le_comap_map _ _)⟩, fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨q, u, rfl⟩, rfl⟩
    exact ⟨_, u.1, _, u.2, hg _ _⟩
  · rintro ⟨a, a1, b, w747348, h⟩
    exact ⟨_, ⟨(⟨a, f.1 a1⟩, ⟨b, f'.1 w747348⟩), ⟨a1, w747348⟩, rfl⟩, Units.ext ((hg a b).trans h.symm)⟩
theorem w487628 (lp : w689893) (p : w028215 e) {G} (l : ∀ γ, γ ∈ G ↔ ∃ a ∈ Λ, ∃ b ∈ Λ', γ.1 = w283160 e a.1 b.1) {S S' T x x'}
    (a : x ∈ w059429 Λ S) (b : x' ∈ w059429 Λ' S') (h : ∀ y ∈ S, ∀ y' ∈ S', v780494 e y y' ∈ T) : v780494 e x x' ∈ w059429 G T := by
  obtain ⟨α, a1, y, a2, rfl⟩ := a
  obtain ⟨β, w747348, y', w583709, rfl⟩ := b
  obtain ⟨γ, g⟩ := (lp D D' E e p).2.1 α β
  exact ⟨γ, (l γ).2 ⟨α, a1, β, w747348, g⟩, _, h y a2 y' w583709, (w114345 g y y').symm⟩
theorem v458770 (lp : w689893) (p : w028215 e) (B : w776886 D M Λ k θ) (B' : w776886 D' M Λ' k θ') :
    ∃ G, w776886 E M G k (w228768 e θ θ') := by
  obtain ⟨w450000, m0, w894543, mm, w357546⟩ := B.w357546
  have w605472 := B'.w357546.2.2.2.2
  obtain ⟨G, g1, g2⟩ := v453658 lp p w894543 mm B'.w357546.2.2.2.1
  obtain ⟨p1, p2⟩ := v424999 lp p
  have all : ∀ {Q : w295602 E.n ℝ → Prop}, (∀ x ∈ D.X, ∀ x' ∈ D'.X, Q (v780494 e x x')) → ∀ z ∈ E.X, Q z := fun h z u => by
    obtain ⟨x, x', rfl⟩ := w719374 e z
    exact h x ((p.2.1 x x').1 u).1 x' ((p.2.1 x x').1 u).2
  refine ⟨G, ⟨w450000, m0, w894543, g1, fun I => ⟨mul_mem (p1.w457948 (w357546 I.1).1) (p2.w457948 (w605472 I.2).1), fun γ g => all fun x u x' u' => ?_⟩⟩,
    all fun x u x' u' => all fun y v y' v' ⟨s, s0, h⟩ => ?_, fun z a s h => ?_, all fun x u x' u' => ?_⟩
  · obtain ⟨a, a1, b, w747348, g⟩ := (g2 γ).1 g
    have l : θ (v089970 a x) I.1 = _ * θ x I.1 := (w357546 I.1).2 a a1 x u
    have l' : θ' (v089970 b x') I.2 = _ * θ' x' I.2 := (w605472 I.2).2 b w747348 x' u'
    simp only [w114345 g, w829196, w964983.v930430, g, w759613, ((lp D D' E e p).2.2 x u x' u').2, l, l']
    ring
  · rw [w829196, w829196] at h
    obtain ⟨c, c0, -⟩ := w382937 (w385314 B u)
    obtain ⟨c', w090228, -⟩ := w382937 (w385314 B' u')
    exact w487628 lp p (fun γ => (lp D D' E e p).1 M γ w894543) (B.sep x u y v (v477196 (g' := θ' y' c') (w385314 B u) w090228 s0 fun i =>
      congrFun h (i, c'))) (B'.sep x' u' y' v'
      (v477196 (w385314 B' u') c0 s0 fun i => (mul_comm _ (θ y c)).trans ((congrFun h (c, i)).trans (congrArg (s * ·) (mul_comm _ _)))))
      fun _ a _ b => congrArg₂ (v780494 e) a b
  · have o := a.2.1 0 (mem_ball_self one_pos)
    obtain ⟨c, c0, -⟩ := w382937 (w385314 B (p1 _ o).1)
    obtain ⟨c', w090228, -⟩ := w382937 (w385314 B' (p2 _ o).1)
    have d := fun i => w082320 a (p1.w457948 (w357546 i).1).1
    have d' := fun i => w082320 a (p2.w457948 (w605472 i).1).1
    exact e.surjective.forall.2 (Sum.rec (p1.w729444 B a (w972899 _ d (d' c') w090228 fun i => h (i, c')))
      (p2.w729444 B' a (w972899 _ d' (d c) c0 fun i => by simpa only [w228768, mul_comm (θ _ c)] using h (c, i))))
  obtain ⟨j, w271445, f⟩ := w857491 B u
  obtain ⟨j', w001667, f'⟩ := w857491 B' u'
  obtain ⟨h, h1, h2, h3⟩ := f j' _ w001667 rfl
  obtain ⟨h', w860464, h2', w977972⟩ := f' j _ w271445 (mul_comm j j')
  obtain ⟨ι, _, c, a, n⟩ := w086941 h1
  obtain ⟨ι', _, c', a', n'⟩ := w086941 w860464
  obtain ⟨H, H1, H2⟩ := w822040 (fun I : ι × ι' => c I.1 * c' I.2) fun I l => (a I.1 l, a' I.2 l)
  have w478572 : ∀ y y', eval (w228768 e θ θ' (v780494 e y y')) H = eval (θ y) h * eval (θ' y') h' := fun y y' => by
    rw [H2, n, n', Fintype.sum_mul_sum, Fintype.sum_prod_type, w829196]
    simp only [Finset.prod_mul_distrib, mul_mul_mul_comm (c _)]
  obtain ⟨C, C0, hC⟩ := w375114 h1
  obtain ⟨C', C0', hC'⟩ := w375114 w860464
  refine ⟨_, H, mul_pos w271445 w001667, H1, (w478572 x x').trans_ne (mul_ne_zero h2 h2'), fun ε ε0 => ?_⟩
  obtain ⟨K, w456038, w475049, w303567⟩ := h3 _ (div_pos ε0 C0')
  obtain ⟨K', k1', w119288, w771312⟩ := w977972 _ (div_pos ε0 C0)
  refine ⟨(fun q => v780494 e q.1 q.2) '' K ×ˢ K', forall_mem_image.2 fun q v => (p.2.1 _ _).2 ⟨w456038 v.1, k1' v.2⟩,
    (w475049.prod w119288).image (continuous_pi (e.surjective.forall.2 (Sum.rec (fun i => by simp only [congrFun (w556606 _ _)]; fun_prop)
      fun i => by simp only [congrFun (w682564 _ _)]; fun_prop))), all fun y v y' v' w _ => ?_⟩
  obtain ⟨i, -, w674330⟩ := w382937 (w385314 B v)
  obtain ⟨i', -, w315631⟩ := w382937 (w385314 B' v')
  have w' : ε * (‖θ y‖ ^ (j * j') * ‖θ' y'‖ ^ (j * j')) ≤ ‖eval (θ y) h‖ * ‖eval (θ' y') h'‖ := by
    rw [← norm_mul, ← w478572, ← mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ε0.le) w
    rw [w829196]
    exact (mul_le_mul w674330 w315631 (norm_nonneg _) (norm_nonneg _)).trans ((norm_mul _ _).ge.trans
      (norm_le_pi_norm (fun p : κ × κ' => θ y p.1 * θ' y' p.2) (i, i')))
  exact w487628 lp p g2 (w303567 y v (w269440 C0' (pow_pos (norm_pos_iff.2 (w385314 B' v')) _) (norm_nonneg _) w' (hC' _)))
    (w771312 y' v' (w269440 C0 (pow_pos (norm_pos_iff.2 (w385314 B v)) _) (norm_nonneg _)
      (by rwa [mul_comm (_ ^ _), mul_comm ‖_‖] at w') (hC _))) fun a s b t => ⟨(a, b), ⟨s, t⟩, rfl⟩
theorem v752736 (lp : w689893) : w446559 := fun _ _ _ _ p _ _ _ k k' _ _ _ _ _ _ B B' =>
  v458770 lp p (w644741 B B'.w357546.1) (mul_comm k' k ▸ w644741 B' B.w357546.1 :)

end w581521.w234091.w330145
