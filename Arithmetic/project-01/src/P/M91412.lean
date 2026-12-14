import Mathlib

set_option autoImplicit false
noncomputable section
namespace w675311.w776185.w979360
open Module Complex
open scoped ComplexConjugate

section lists
variable {W A : Type} [AddCommGroup W] [Module ℂ W] [Ring A] [Module ℂ A] {f : W →ₗ[ℂ] A}
theorem swap (h : ∀ x, f x * f x = 0) (x y : W) : f x * f y + f y * f x = 0 := by
  have := h (x + y)
  rwa [map_add, add_mul, mul_add, mul_add, h, h, zero_add, add_zero] at this
theorem w265437 (h : ∀ x, f x * f x = 0) {x : W} (l : List W) (m : x ∈ l) : f x * (l.map f).prod = 0 := by
  induction l with
  | nil => exact absurd m List.not_mem_nil
  | cons y l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 m with rfl | m
    · rw [h, zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (swap h x y), neg_mul, mul_assoc, ih m, mul_zero, neg_zero]
theorem w251931 (h : ∀ x, f x * f x = 0) {x : W} (l : List W) (m : x ∈ l) : (l.map f).reverse.prod * f x = 0 := by
  induction l with
  | nil => exact absurd m List.not_mem_nil
  | cons y l ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, mul_assoc]
    rcases List.mem_cons.1 m with rfl | m
    · rw [h, mul_zero]
    · rw [eq_neg_of_add_eq_zero_left (swap h y x), mul_neg, ← mul_assoc, ih m, zero_mul, neg_zero]
end lists

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

structure v930451 (e : W →ₗ[ℂ] End ℂ V) (c : Dual ℂ W →ₗ[ℂ] End ℂ V) (o : V) : Prop where
  w221971 : ∀ x, e x * e x = 0
  cc : ∀ d, c d * c d = 0
  w382967 : ∀ d x u, c d (e x u) = d x • u - e x (c d u)
  co : ∀ d, c d o = 0
  cyc : ∀ S : Submodule ℂ V, o ∈ S → (∀ x, ∀ u ∈ S, e x u ∈ S) → S = ⊤
  univ : ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (f : W →ₗ[ℂ] End ℂ M), (∀ x, f x * f x = 0) → ∀ m,
    ∃ F : V →ₗ[ℂ] M, F o = m ∧ ∀ x u, F (e x u) = f x (F u)

theorem v929462 : v930451 (LinearMap.mul ℂ (ExteriorAlgebra ℂ W) ∘ₗ ExteriorAlgebra.ι ℂ) (CliffordAlgebra.contractLeft (Q := 0)) 1 where
  w221971 x := LinearMap.ext fun u => by
    change ExteriorAlgebra.ι ℂ x * (ExteriorAlgebra.ι ℂ x * u) = 0
    rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
  cc d := LinearMap.ext fun u => CliffordAlgebra.contractLeft_contractLeft d u
  w382967 d x u := CliffordAlgebra.contractLeft_ι_mul d x u
  co d := CliffordAlgebra.contractLeft_one _ d
  cyc S h1 h := Submodule.eq_top_iff'.2 fun u => by
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r h1
    | add x y hx hy => exact S.add_mem hx hy
    | ι_mul x m hx => exact h _ _ hx
  univ M _ _ f hf m := ⟨LinearMap.applyₗ m ∘ₗ (ExteriorAlgebra.lift ℂ ⟨f, hf⟩).toLinearMap, by simp, fun x u => by
    change ExteriorAlgebra.lift ℂ ⟨f, hf⟩ (ExteriorAlgebra.ι ℂ x * u) m = f x (ExteriorAlgebra.lift ℂ ⟨f, hf⟩ u m)
    rw [map_mul, ExteriorAlgebra.lift_ι_apply]
    rfl⟩

variable {e : W →ₗ[ℂ] End ℂ V} {c : Dual ℂ W →ₗ[ℂ] End ℂ V} {o : V}

theorem v930451.move {V' : Type} [AddCommGroup V'] [Module ℂ V'] (p : v930451 e c o) (φ : V ≃ₗ[ℂ] V') :
    ∃ (e' : W →ₗ[ℂ] End ℂ V') (c' : Dual ℂ W →ₗ[ℂ] End ℂ V'), v930451 e' c' (φ o) := by
  obtain ⟨e', he⟩ : ∃ e' : W →ₗ[ℂ] End ℂ V', ∀ x u, e' x u = φ (e x (φ.symm u)) := ⟨φ.conj.toLinearMap ∘ₗ e, fun _ _ => rfl⟩
  obtain ⟨c', hc⟩ : ∃ c' : Dual ℂ W →ₗ[ℂ] End ℂ V', ∀ x u, c' x u = φ (c x (φ.symm u)) := ⟨φ.conj.toLinearMap ∘ₗ c, fun _ _ => rfl⟩
  refine ⟨e', c', fun x => LinearMap.ext fun u => ?_, fun x => LinearMap.ext fun u => ?_, fun d x u => ?_, fun d => ?_, fun S h1 h => ?_,
    fun M _ _ f hf m => ?_⟩
  · rw [End.mul_apply, he, he, φ.symm_apply_apply, ← End.mul_apply, p.w221971]
    simp
  · rw [End.mul_apply, hc, hc, φ.symm_apply_apply, ← End.mul_apply, p.cc]
    simp
  · rw [hc, he, he, hc, φ.symm_apply_apply, φ.symm_apply_apply, p.w382967, map_sub, map_smul, φ.apply_symm_apply]
  · rw [hc, φ.symm_apply_apply, p.co, map_zero]
  · have := p.cyc (S.comap φ.toLinearMap) h1 fun x u m => by
      have := h x (φ u) m
      rwa [he, φ.symm_apply_apply] at this
    refine Submodule.eq_top_iff'.2 fun u => ?_
    have k : φ (φ.symm u) ∈ S := Submodule.eq_top_iff'.1 this (φ.symm u)
    rwa [φ.apply_symm_apply] at k
  · obtain ⟨F, w459039, w367924⟩ := p.univ M f hf m
    refine ⟨F ∘ₗ φ.symm.toLinearMap, ?_, fun x u => ?_⟩
    · change F (φ.symm (φ o)) = m
      rw [φ.symm_apply_apply, w459039]
    · change F (φ.symm (e' x u)) = f x (F (φ.symm u))
      rw [he, φ.symm_apply_apply, w367924]

theorem v452872 (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    ∃ (m : ℕ) (e : W →ₗ[ℂ] End ℂ (Fin m → ℂ)) (c : Dual ℂ W →ₗ[ℂ] End ℂ (Fin m → ℂ)) (o : Fin m → ℂ), v930451 e c o := by
  haveI : FiniteDimensional ℂ (ExteriorAlgebra ℂ W) := (finBasis ℂ W).ExteriorAlgebra.finiteDimensional_of_finite
  obtain ⟨e, c, p⟩ := (v929462 (W := W)).move (finBasis ℂ (ExteriorAlgebra ℂ W)).equivFun
  exact ⟨_, e, c, _, p⟩

theorem v930451.v777704 (p : v930451 e c o) (P : V → Prop) (h1 : P o) (ha : ∀ u v, P u → P v → P (u + v)) (hs : ∀ (a : ℂ) u, P u → P (a • u))
    (he : ∀ x u, P u → P (e x u)) (u : V) : P u :=
  Submodule.eq_top_iff'.1 (p.cyc ⟨⟨⟨{u | P u}, fun a b => ha _ _ a b⟩, by simpa using hs 0 o h1⟩, fun a _ b => hs a _ b⟩ h1 he) u

theorem v930451.v130047 (p : v930451 e c o) {d : Dual ℂ W} (m : List W) (h : ∀ x ∈ m, d x = 0) : c d ((m.map e).prod o) = 0 := by
  induction m with
  | nil => exact p.co d
  | cons y m ih =>
    rw [List.map_cons, List.prod_cons, End.mul_apply, p.w382967, h y List.mem_cons_self, ih fun x k => h x (List.mem_cons_of_mem _ k), zero_smul,
      map_zero, sub_zero]

theorem v930451.v105279 (p : v930451 e c o) (l : List (W × Dual ℂ W)) (w857491 : l.Pairwise fun a b => a.2 b.1 = 0) (one : ∀ a ∈ l, a.2 a.1 = 1) :
    ((l.map Prod.snd).map c).reverse.prod (((l.map Prod.fst).map e).prod o) = o := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h, w857491⟩ := List.pairwise_cons.1 w857491
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      End.mul_apply, End.mul_apply, p.w382967, one a List.mem_cons_self, one_smul, p.v130047 _ (List.forall_mem_map.2 h), map_zero, sub_zero]
    exact ih w857491 fun b k => one b (List.mem_cons_of_mem _ k)

theorem v930451.v584265 (p : v930451 e c o) {T : V} (eT : ∀ x, e x T = 0) (L : List (Dual ℂ W)) (w807418 : (L.map c).reverse.prod T = o)
    (μ : V →ₗ[ℂ] ℂ) (m1 : μ T = 0) (w066881 : ∀ d u, μ (c d u) = 0) (u : V) : μ u = 0 := by
  obtain ⟨S, hT, hc, w544947⟩ : ∃ S : Submodule ℂ V, T ∈ S ∧ (∀ d, ∀ u ∈ S, c d u ∈ S) ∧
      ∀ S' : Submodule ℂ V, T ∈ S' → (∀ d, ∀ u ∈ S', c d u ∈ S') → S ≤ S' :=
    ⟨sInf {S | T ∈ S ∧ ∀ d, ∀ u ∈ S, c d u ∈ S}, Submodule.mem_sInf.2 fun _ h => h.1,
      fun d u m => Submodule.mem_sInf.2 fun S h => h.2 d u (Submodule.mem_sInf.1 m S h), fun _ a b => sInf_le ⟨a, b⟩⟩
  have pr : ∀ L : List (Dual ℂ W), ∀ u ∈ S, (L.map c).reverse.prod u ∈ S := fun L => by
    induction L with
    | nil => exact fun u m => m
    | cons d L ih =>
      intro u m
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, End.mul_apply]
      exact ih _ (hc d u m)
  have st : ∀ x, S ≤ S ⊓ S.comap (e x) := fun x => w544947 _ ⟨hT, by
      change e x T ∈ S
      rw [eT]
      exact S.zero_mem⟩ fun d u m => ⟨hc d u m.1, by
      change e x (c d u) ∈ S
      rw [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (p.w382967 d x u))]
      exact S.sub_mem (S.smul_mem _ m.1) (hc d _ m.2)⟩
  have top := p.cyc S (w807418 ▸ pr L T hT) fun x u m => (st x m).2
  exact w544947 (LinearMap.ker μ) m1 (fun d u _ => w066881 d u) (Submodule.eq_top_iff'.1 top u)

theorem v930451.v489398 (p : v930451 e c o) (κ : W →ₗ⋆[ℂ] W) (τ : V →ₗ[ℂ] ℂ) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ u, q o u = conj (τ u)) ∧ ∀ x v u, q (e x v) u = q v (e (κ x) u) := by
  obtain ⟨f, hf⟩ : ∃ f : W →ₗ[ℂ] End ℂ (V →ₗ⋆[ℂ] ℂ), ∀ x φ u, f x φ u = φ (e (κ x) u) :=
    ⟨{ toFun := fun x => { toFun := fun φ => φ ∘ₛₗ e (κ x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
       map_add' := fun x y => LinearMap.ext fun φ => LinearMap.ext fun u => by
        change φ (e (κ (x + y)) u) = φ (e (κ x) u) + φ (e (κ y) u)
        rw [map_add, map_add, LinearMap.add_apply, map_add]
       map_smul' := fun a x => LinearMap.ext fun φ => LinearMap.ext fun u => by
        change φ (e (κ (a • x)) u) = a • φ (e (κ x) u)
        rw [LinearMap.map_smulₛₗ κ, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ φ, conj_conj] }, fun _ _ _ => rfl⟩
  obtain ⟨F, w459039, w367924⟩ := p.univ _ f (fun x => LinearMap.ext fun φ => LinearMap.ext fun u => by
    rw [End.mul_apply, hf, hf, ← End.mul_apply, p.w221971]
    simp) ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ τ)
  exact ⟨F, fun u => by rw [w459039]; rfl, fun x v u => by rw [w367924, hf]⟩

theorem v930451.v137121 (p : v930451 e c o) (κ : W →ₗ⋆[ℂ] W) (hκ : ∀ x, κ (κ x) = x) (l : List (W × Dual ℂ W)) (m : List W)
    (hl : l.map Prod.fst = (m.map κ).reverse ++ m) (w857491 : l.Pairwise fun a b => a.2 b.1 = 0) (one : ∀ a ∈ l, a.2 a.1 = 1)
    (s1 : ∀ x, x ∈ Submodule.span ℂ {x | x ∈ l.map Prod.fst}) (s2 : ∀ d, d ∈ Submodule.span ℂ {d | d ∈ l.map Prod.snd}) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ x v u, q (e x v) u = q v (e (κ x) u)) ∧
      (∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u) ∧ (∀ v u, conj (q v u) = q u v) ∧
      q ((m.map e).prod o) ((m.map e).prod o) = 1 := by
  obtain ⟨ε, w873955, -⟩ := p.univ ℂ 0 (fun _ => by simp) 1
  have w807418 := p.v105279 l w857491 one
  have eT : ∀ x, e x * ((l.map Prod.fst).map e).prod = 0 := fun x => by
    induction s1 x using Submodule.span_induction with
    | mem y k => exact w265437 p.w221971 _ k
    | zero => rw [map_zero, zero_mul]
    | add y z _ _ a b => rw [map_add, add_mul, a, b, add_zero]
    | smul a y _ b => rw [map_smul, smul_mul_assoc, b, smul_zero]
  have Dc : ∀ d, ((l.map Prod.snd).map c).reverse.prod * c d = 0 := fun x => by
    induction s2 x using Submodule.span_induction with
    | mem y k => exact w251931 p.cc _ k
    | zero => rw [map_zero, mul_zero]
    | add y z _ _ a b => rw [map_add, mul_add, a, b, add_zero]
    | smul a y _ b => rw [map_smul, mul_smul_comm, b, smul_zero]
  have un := p.v584265 (T := ((l.map Prod.fst).map e).prod o) (fun x => by rw [← End.mul_apply, eT]; rfl) _ w807418
  obtain ⟨τ, t1, t2⟩ : ∃ τ : V →ₗ[ℂ] ℂ, τ (((l.map Prod.fst).map e).prod o) = 1 ∧ ∀ d u, τ (c d u) = 0 :=
    ⟨ε ∘ₗ ((l.map Prod.snd).map c).reverse.prod, by rw [LinearMap.comp_apply, w807418, w873955], fun d u => by
      rw [LinearMap.comp_apply, ← End.mul_apply, Dc]
      simp⟩
  rw [hl, List.map_append, List.prod_append, End.mul_apply] at un t1
  obtain ⟨q, w087246, w105579⟩ := p.v489398 κ τ
  have w358612 : ∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u := fun d d' h =>
    p.v777704 _ (fun u => by rw [w087246, t2, p.co, map_zero, map_zero]; rfl) (fun v w a b u => by simp only [map_add, LinearMap.add_apply, a, b])
      (fun a v b u => by simp only [map_smul, LinearMap.smul_apply, b]) fun x v a u => by
      rw [w105579, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (p.w382967 d (κ x) u)), map_sub, LinearMap.map_smulₛₗ, a, p.w382967, map_sub, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, w105579, h]
  have mv : ∀ (m : List W) v u, q ((m.map e).prod v) u = q v (((m.map κ).reverse.map e).prod u) := fun m v => by
    induction m with
    | nil => exact fun _ => rfl
    | cons y m ih =>
      intro u
      rw [List.map_cons, List.prod_cons, End.mul_apply, w105579, ih, List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, End.mul_apply]
  have tt : q ((m.map e).prod o) ((m.map e).prod o) = 1 := by rw [mv, w087246, t1, map_one]
  have mm : (((m.map κ).reverse).map κ).reverse = m := by
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    exact List.map_id'' hκ m
  have w862949 : ∀ u, q u o - τ u = 0 := un (q.flip o - τ) (by
      change q _ o - τ _ = 0
      rw [t1, mv, mm, tt, sub_self]) fun d' u => by
    change q _ o - τ _ = 0
    rw [t2, ← w358612 { toFun := fun x => conj (d' (κ x))
                        map_add' := fun x y => by rw [map_add, map_add, map_add]
                        map_smul' := fun a x => by rw [LinearMap.map_smulₛₗ κ, map_smul, smul_eq_mul, map_mul, conj_conj]; rfl } d'
      (fun x => by
        change _ = conj (conj (d' (κ (κ x))))
        rw [conj_conj, hκ]), p.co, map_zero, sub_zero]
  refine ⟨q, w105579, w358612, p.v777704 _ (fun u => ?_) (fun v w a b u => ?_) (fun a v b u => ?_) fun x v a u => ?_, tt⟩
  · rw [w087246, conj_conj, sub_eq_zero.1 (w862949 u)]
  · rw [map_add, LinearMap.add_apply, map_add, a, b, map_add]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, b, LinearMap.map_smulₛₗ, smul_eq_mul]
  · rw [w105579, a, w105579, hκ]

theorem v930451.v761929 (p : v930451 e c o) (κ : W →ₗ⋆[ℂ] W) (hκ : ∀ x, κ (κ x) = x) {n : ℕ} (a : Fin n → W) (α β : Fin n → Dual ℂ W)
    (h1 : ∀ j k, α j (a k) = if k = j then 1 else 0) (h2 : ∀ j k, β j (κ (a k)) = if k = j then 1 else 0) (h3 : ∀ j k, β j (a k) = 0)
    (dec : ∀ x, x = ∑ j, (α j x • a j + β j x • κ (a j))) :
    ∃ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ x v u, q (e x v) u = q v (e (κ x) u)) ∧
      (∀ d d' : Dual ℂ W, (∀ x, d' x = conj (d (κ x))) → ∀ v u, q v (c d u) = q (c d' v) u) ∧ (∀ v u, conj (q v u) = q u v) ∧
      q (((List.ofFn a).map e).prod o) (((List.ofFn a).map e).prod o) = 1 := by
  have m1 : ∀ j, (a j, α j) ∈ (List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j) := fun j =>
    List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩)
  have w066881 : ∀ j, (κ (a j), β j) ∈ (List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j) := fun j =>
    List.mem_append_left _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩))
  refine p.v137121 κ hκ ((List.ofFn fun j => (κ (a j), β j)).reverse ++ List.ofFn fun j => (a j, α j)) _ ?_ ?_ (fun x k => ?_) (fun x => ?_) fun d => ?_
  · rw [List.map_append, List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  · refine List.pairwise_append.2 ⟨List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun j k t => ?_), List.pairwise_ofFn.2 fun j k t => ?_,
      fun x s y t => ?_⟩
    · exact (h2 k j).trans (if_neg t.ne)
    · exact (h1 j k).trans (if_neg t.ne')
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 s)
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 t
      exact h3 j k
  · rcases List.mem_append.1 k with k | k
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 k)
      exact (h2 j j).trans (if_pos rfl)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 k
      exact (h1 j j).trans (if_pos rfl)
  · rw [dec x]
    exact Submodule.sum_mem _ fun j _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, m1 j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, w066881 j, rfl⟩)))
  · have : d = ∑ j, (d (a j) • α j + d (κ (a j)) • β j) := LinearMap.ext fun x => by
      conv_lhs => rw [dec x]
      simp only [map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, m1 j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2 ⟨_, w066881 j, rfl⟩)))

theorem split {n : ℕ} (ξ : (Fin n → ℂ) →L[ℝ] ℂ) (y : Fin n → ℂ) :
    ξ y = ∑ j, ((1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I))) * y j + (1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I))) * conj (y j)) := by
  have h : y = ∑ j, ((y j).re • (Pi.single j 1 : Fin n → ℂ) + (y j).im • (Pi.single j I : Fin n → ℂ)) := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', ← Pi.single_smul', ← Pi.single_add, real_smul, real_smul, mul_one, re_add_im]
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, real_smul, real_smul]
  have k : conj (y j) = (y j).re - (y j).im * I := Complex.ext (by simp) (by simp)
  have k' := re_add_im (y j)
  rw [k]
  generalize ((y j).re : ℂ) = r at k' ⊢
  generalize ((y j).im : ℂ) = s at k' ⊢
  rw [← k']
  linear_combination (ξ (Pi.single j I) * s) * I_mul_I

theorem v046139 {m : ℕ} (q : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ⋆[ℂ] ℂ) :
    ∃ Q : (Fin m → ℂ) →L⋆[ℂ] (Fin m → ℂ) →L[ℂ] ℂ, ∀ u v, Q u v = q v u := by
  obtain ⟨Q, hQ⟩ : ∃ Q : (Fin m → ℂ) →ₗ⋆[ℂ] (Fin m → ℂ) →L[ℂ] ℂ, ∀ u v, Q u v = q v u :=
    ⟨(LinearMap.toContinuousLinearMap : ((Fin m → ℂ) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₛₗ q.flip, fun _ _ => rfl⟩
  have k : Continuous Q := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    { toFun := Q, map_add' := map_add Q, map_smul' := fun r u => by
        rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, conj_ofReal, RingHom.id_apply, Complex.coe_smul] }
  exact ⟨⟨Q, k⟩, hQ⟩

end w675311.w776185.w979360
