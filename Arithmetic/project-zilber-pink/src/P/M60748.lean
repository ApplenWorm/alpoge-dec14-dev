import P.M47458

set_option autoImplicit false
noncomputable section
namespace w175273.M
open MvPolynomial w175273.T
open w810138 (w478944)
open w810138.F (v556251 w704162 v827334)
open w228282 (Over w145791 v109832 w701656 w890535 w979088 v857391 w397363)
open w228282.C (w807427 w097175 w678438 w178309 w885977)
variable {A κ κ' ι ι' : Type} {X W : Set A} {K : Subfield ℂ} {φ : A → κ → ℂ} {ψ : A → ι → ℂ}

theorem w131579 {𝓕 : Set (A → ℂ)} : v556251 X 𝓕 W ↔ W ⊆ X ∧ ∀ p ∈ X, (∀ f ∈ 𝓕, (∀ q ∈ W, f q = 0) → f p = 0) → p ∈ W :=
  ⟨fun ⟨_, s, e⟩ => ⟨fun _ h => (e.le h).1, fun _ m h => e.ge ⟨m, fun f a => h f (s a) fun _ w => (e.le w).2 f a⟩⟩,
    fun ⟨s, h⟩ => ⟨{f ∈ 𝓕 | ∀ q ∈ W, f q = 0}, fun _ h => h.1, subset_antisymm (fun q m => ⟨s m, fun _ a => a.2 q m⟩)
      fun p m => h p m.1 fun f a b => m.2 f ⟨a, b⟩⟩⟩
theorem w961292 {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∑ i ∈ s, f i) :=
  fun m => by rw [coeff_sum]; exact sum_mem fun i a => h i a m
theorem w229980 {τ : Type} {s : Finset τ} {f : τ → MvPolynomial κ ℂ} (h : ∀ i ∈ s, Over K (f i)) : Over K (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Over K) (fun _ _ => w228282.Over.mul) (v109832.2 ⟨1, map_one _⟩) h
theorem w248185 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) {x y : κ → ℂ} : w478944 x y → (eval y P = 0 ↔ eval x P = 0) := by
  rintro ⟨s, s0, rfl⟩
  rw [w145791 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
theorem w684456 {P : MvPolynomial κ ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (j) :
    eval (w504903 u v) (rename (·, j) P) = v j ^ n * eval u P := by
  rw [eval_rename, show (w504903 u v ∘ (·, j)) = v j • u from funext fun _ => mul_comm _ _, w145791 h]
theorem w660582 {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (u : κ → ℂ) (v : ι → ℂ) (i) :
    eval (w504903 u v) (rename (i, ·) P) = u i ^ n * eval v P := by
  rw [eval_rename, show (w504903 u v ∘ (i, ·)) = u i • v from rfl, w145791 h]
theorem w123468 {u : κ → ℂ} {v : ι → ℂ} {i j} (h : w504903 u v (i, j) ≠ 0) :
    (fun c => w504903 u v (Sum.elim (·, j) (i, ·) c) / w504903 u v (i, j)) = Sum.elim ((u i)⁻¹ • u) ((v j)⁻¹ • v) := by
  funext c
  rcases c with c | c
  · exact (mul_div_mul_right _ _ (right_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
  · exact (mul_div_mul_left _ _ (left_ne_zero_of_mul h)).trans (div_eq_inv_mul _ _)
theorem w643348 {u u' : κ → ℂ} {v v' : ι → ℂ} (h : w478944 (w504903 u v) (w504903 u' v')) (a : w504903 u' v' ≠ 0) : w478944 u u' ∧ w478944 v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨⟨i, j⟩, a⟩ := Function.ne_iff.1 a
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  obtain ⟨hi, hj⟩ := mul_ne_zero_iff.1 a
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne a))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩
theorem v291750 (nz : ∀ p ∈ X, φ p ≠ 0 ∧ ψ p ≠ 0) (s : W ⊆ X) (h : ∀ p ∈ X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → (∀ Q, Over K Q →
    (∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • φ q) (b • ψ q)) Q = 0) →
      eval (Sum.elim (a • φ p) (b • ψ p)) Q = 0) → p ∈ W) : v556251 X (w704162 (fun p => w504903 (φ p) (ψ p)) K) W :=
  w131579.2 ⟨s, fun p m z => by
    obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 (w016688 (nz p m).1 (nz p m).2)
    refine h p m _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c)) fun Q o w => ?_
    obtain ⟨n, G, g1, g2, w731638⟩ := w228282.w475112 (w807427 o (Sum.elim (·, j) (i, ·))) (i, j)
    have e : ∀ q, w504903 (φ q) (ψ q) (i, j) ≠ 0 → (eval (w504903 (φ q) (ψ q)) G = 0 ↔
        eval (Sum.elim ((φ q i)⁻¹ • φ q) ((ψ q j)⁻¹ • ψ q)) Q = 0) := fun q c => by
      rw [w731638 _ c, mul_eq_zero_iff_left (pow_ne_zero _ c), eval_rename, ← w123468 c]; rfl
    have := z _ ⟨_, _, (isHomogeneous_X ℂ (i, j)).mul g1, (w701656 K _).mul g2, rfl⟩ fun q a => by
      simp only [map_mul, eval_X]
      exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun c => (e q c).2
        (w q a _ _ (inv_ne_zero (left_ne_zero_of_mul c)) (inv_ne_zero (right_ne_zero_of_mul c))))
    simp only [map_mul, eval_X] at this
    exact (e p c).1 ((mul_eq_zero.1 this).resolve_left c)⟩
theorem w119676 (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (P : MvPolynomial (κ' × ι') ℂ) (u v) :
    eval (Sum.elim u v) (bind₁ (fun c => rename Sum.inl (F c.1) * rename Sum.inr (G c.2)) P) =
      eval (w504903 (fun i => eval u (F i)) fun j => eval v (G j)) P := by
  simp only [w979088, map_mul, eval_rename]; rfl
theorem w683317 {φ' : A → κ' → ℂ} {ψ' : A → ι' → ℂ} (F : κ' → MvPolynomial κ ℂ) (G : ι' → MvPolynomial ι ℂ) (o : ∀ i, Over K (F i))
    (o' : ∀ i, Over K (G i)) (h : ∀ p ∈ X, (φ p ≠ 0 ∧ ψ p ≠ 0) ∧ ∀ a : ℂ, a ≠ 0 → w478944 (φ' p) (fun i => eval (a • φ p) (F i)) ∧
      w478944 (ψ' p) fun i => eval (a • ψ p) (G i)) (c : v556251 X (w704162 (fun p => w504903 (φ' p) (ψ' p)) K) W) :
    v556251 X (w704162 (fun p => w504903 (φ p) (ψ p)) K) W := by
  obtain ⟨s, c⟩ := w131579.1 c
  refine v291750 (fun p m => (h p m).1) s fun p m a b a0 w277002 z => c p m ?_
  rintro _ ⟨n, P, hP, w289015, rfl⟩ w
  have e := fun q m a b a0 w277002 => w248185 hP (w390009 ((h q m).2 a a0).1 ((h q m).2 b w277002).2)
  exact (e p m a b a0 w277002).1 ((w119676 F G P _ _).symm.trans (z _ (w890535 w289015 _ fun c => (w807427 (o _) _).mul
    (w807427 (o' _) _)) fun q u a b a0 w277002 => (w119676 F G P _ _).trans ((e q (s u) a b a0 w277002).2 (w q u))))
theorem w194280 (u : κ → ℂ) {a : ℂ} (h : a ≠ 0) : w478944 u fun i => eval (a • u) (.X i) := ⟨a, h, funext fun _ => eval_X _⟩

theorem w228768 : w511574 := fun A A' κ κ' _ _ X X' θ θ' 𝒯 w942810 m m' => by
  classical
  refine ⟨⟨((𝒯 ×ˢ w942810) ×ˢ Finset.univ).image fun t : _ × κ × κ' => insert t.2.1 t.1.1 ×ˢ insert t.2.2 t.1.2,
    fun p h => w016688 (m.ne _ h.1) (m'.ne _ h.2), fun p h => ?_, fun x _ ⟨_, t, t0⟩ z => ?_⟩, fun K W s => ⟨fun c => ?_, fun ⟨𝓡, o, h⟩ =>
      v291750 (fun p h => ⟨m.ne _ h.1, m'.ne _ h.2⟩) s fun p u a b a0 w277002 z => (h _ u.1 _ u.2 a b a0 w277002).1 fun f v =>
        z f (o f v) fun q w a b a0 w277002 => (h _ (s w).1 _ (s w).2 a b a0 w277002).2 w f v⟩⟩
  · obtain ⟨T, t, t0⟩ := m.w344779 _ h.1
    obtain ⟨T', t', t1⟩ := m'.w344779 _ h.2
    obtain ⟨i, a⟩ := Function.ne_iff.1 (m.ne _ h.1)
    obtain ⟨j, b⟩ := Function.ne_iff.1 (m'.ne _ h.2)
    refine ⟨_, Finset.mem_image_of_mem _ (a := ((T, T'), i, j)) (by simp [t, t']), Finset.prod_ne_zero_iff.2 fun c u => ?_⟩
    obtain ⟨u, v⟩ := Finset.mem_product.1 u
    exact mul_ne_zero ((Finset.mem_insert.1 u).elim (fun e => e ▸ a) (Finset.prod_ne_zero_iff.1 t0 _))
      ((Finset.mem_insert.1 v).elim (fun e => e ▸ b) (Finset.prod_ne_zero_iff.1 t1 _))
  · obtain ⟨⟨⟨T, T'⟩, i, j⟩, u, rfl⟩ := Finset.mem_image.1 t
    obtain ⟨u, v⟩ := Finset.mem_product.1 (Finset.mem_product.1 u).1
    replace t0 := fun a b c d => Finset.prod_ne_zero_iff.1 t0 (a, b) (Finset.mem_product.2 ⟨c, d⟩)
    have c := t0 i j (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
    obtain ⟨p, hp, a⟩ := m.image (fun k => x (k, j)) (Function.ne_iff.2 ⟨i, c⟩) ⟨T, u, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 k j (Finset.mem_insert_of_mem w) (Finset.mem_insert_self _ _)⟩ fun n P hP w => (eval_rename (·, j) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (w684456 hP _ _ j).trans (mul_eq_zero_of_right _ (w _ y.1)))
    obtain ⟨p', hp', b⟩ := m'.image (fun k => x (i, k)) (Function.ne_iff.2 ⟨j, c⟩) ⟨T', v, Finset.prod_ne_zero_iff.2 fun k w =>
      t0 i k (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem w)⟩ fun n P hP w => (eval_rename (i, ·) x P).symm.trans
        (z n _ hP.rename_isHomogeneous fun q y => (w660582 hP _ _ i).trans (mul_eq_zero_of_right _ (w _ y.2)))
    refine ⟨(p, p'), ⟨hp, hp'⟩, w228282.C.w864450 (w390009 a b) (w228282.C.w203803 ⟨_, c, funext fun k => ?_⟩)⟩
    have := z _ _ (((isHomogeneous_X ℂ (k.1, j)).mul (isHomogeneous_X ℂ (i, k.2))).sub
      ((isHomogeneous_X ℂ (i, j)).mul (isHomogeneous_X ℂ k))) fun q _ => by simp only [map_sub, map_mul, eval_X]; ring
    simp only [map_sub, map_mul, eval_X, sub_eq_zero] at this
    exact this
  · refine ⟨{Q | Over K Q ∧ ∀ q ∈ W, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → eval (Sum.elim (a • θ q.1) (b • θ' q.2)) Q = 0}, fun _ h => h.1,
      fun p u p' v a b a0 w277002 => ⟨fun z => (w131579.1 c).2 _ ⟨u, v⟩ ?_, fun w f h => h.2 _ w a b a0 w277002⟩⟩
    rintro _ ⟨n, P, hP, w289015, rfl⟩ w
    have e := fun (q : A × A') a b a0 w277002 => w248185 hP (w390009 (w194280 (θ q.1) (a := a) a0) (w194280 (θ' q.2) (a := b) w277002))
    exact (e (p, p') a b a0 w277002).1 ((w119676 .X .X P _ _).symm.trans (z _ ⟨w890535 w289015 _ fun c => (w807427 (w701656 _ _) _).mul
      (w807427 (w701656 _ _) _), fun q u a b a0 w277002 => (w119676 .X .X P _ _).trans ((e q a b a0 w277002).2 (w q u))⟩))

theorem w425295 [Fintype κ] [Fintype ι] (hR : w228282.w771037) {x : κ → ℂ} {y : ι → ℂ} (x0 : x ≠ 0) (w253539 : y ≠ 0) :
    v857391 K (w504903 x y) = v857391 K y + v857391 (w397363 K y) x := by
  have z0 := w016688 x0 w253539
  obtain ⟨i, a⟩ := Function.ne_iff.1 x0
  obtain ⟨j, b⟩ := Function.ne_iff.1 w253539
  obtain ⟨-, e1, e2, -⟩ := hR _ _ K _ _ z0 w253539
  replace e2 := e2.1 fun c₀ c => w885977 ((mul_div_mul_left _ _ a).subst (motive := (· ∈ _)) (w178309 K (w504903 x y) (i, c₀) (i, c)))
  have w694113 := w228282.w604793 hR (K := w397363 K y) x0 z0 fun c₀ c => w885977 (w006063 (fun _ _ => w178309 _ _ _ _)
    (fun _ _ => (le_sup_left : w397363 K y ≤ _) (w178309 _ _ _ _)) c c₀)
  have w033666 := w228282.w604793 hR (K := w397363 K y) z0 x0 fun c₀ c =>
    w885977 ((mul_div_mul_right _ _ b).subst (motive := (· ∈ _)) (w178309 _ (w504903 x y) (c₀, j) (c, j)))
  omega
theorem den {v : ι → ℂ} {a : ℂ} (a0 : a ≠ 0) {P : MvPolynomial κ ℂ} (o : Over (w397363 K v) P) :
    ∃ R, Over K R ∧ ∀ u, eval (Sum.elim u (a • v)) R = 0 ↔ eval u P = 0 := by
  classical
  let S := ((eval (a • v)).comp (map K.subtype)).range
  have le : w397363 K v ≤ Subfield.closure S := sup_le (fun t h => Subfield.subset_closure ⟨C ⟨t, h⟩, by simp⟩)
    (Subfield.closure_le.2 (by
      rintro _ ⟨c₀, c, rfl⟩
      rw [← mul_div_mul_left _ _ a0]
      exact div_mem (Subfield.subset_closure ⟨.X c, by simp⟩) (Subfield.subset_closure ⟨.X c₀, by simp⟩)))
  have : ∀ m, ∃ b ∈ S, b ≠ 0 ∧ b * P.coeff m ∈ S := fun m => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 (le (o m))
    rw [Subring.closure_eq] at hy hz
    by_cases h : z = 0
    · exact ⟨1, one_mem _, one_ne_zero, by rw [← e, h, div_zero, mul_zero]; exact zero_mem _⟩
    · exact ⟨z, hz, h, by rwa [← e, mul_div_cancel₀ _ h]⟩
  choose b w747348 w277002 w583709 using this
  have : ∀ m ∈ P.support, (∏ n ∈ P.support, b n) * P.coeff m ∈ S := fun m h => by
    rw [← Finset.prod_erase_mul _ _ h, mul_assoc]
    exact mul_mem (prod_mem fun n _ => w747348 n) (w583709 m)
  choose! q hq using this
  refine ⟨∑ m ∈ P.support, rename Sum.inr (map K.subtype (q m)) * rename Sum.inl (monomial m 1), w961292 fun m _ =>
    (w807427 (v109832.2 ⟨_, rfl⟩) _).mul (w807427 (w228282.C.w028185 K m) _), fun u => ?_⟩
  rw [← mul_eq_zero_iff_left (b := eval u P) (Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ P.support) => w277002 n), w967485 u, Finset.mul_sum, map_sum,
    Finset.sum_congr rfl fun m h => ?_]
  rw [map_mul, eval_rename, eval_rename, w678438, one_mul, ← mul_assoc, ← hq m h]; rfl
theorem w535258 {p q : A} (h : q ∈ w810138.F.v807956 X (fun p => w504903 (φ p) (ψ p)) K p) (e : ψ q = ψ p) (z : w504903 (φ q) (ψ q) ≠ 0)
    {P : MvPolynomial κ ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (o : Over (w397363 K (ψ p)) P) (w : eval (φ p) P = 0) : eval (φ q) P = 0 := by
  obtain ⟨⟨i, j⟩, c⟩ := Function.ne_iff.1 z
  have c' := (w228282.C.w138430 h c).1
  obtain ⟨R, w085012, w316332⟩ := den (inv_ne_zero (right_ne_zero_of_mul c')) o
  have := w228282.C.w693976 h c (Sum.elim (·, j) (i, ·)) w085012 (by
    rw [w123468 c', w316332, w145791 hP, w, mul_zero])
  rwa [w123468 c, e, w316332, w248185 hP ⟨_, inv_ne_zero (left_ne_zero_of_mul c), rfl⟩] at this
end w175273.M
