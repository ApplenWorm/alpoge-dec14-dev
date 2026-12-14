import P.M03544
import P.M74775
import P.M57578

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.E
open Matrix MvPolynomial w581521.w063846 w581521.H
open w810138.w250134 (w153745 w059768)
open w581521.w964983.P (w902096)

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem v840495 {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem v362421 {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : w524790 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [v840495 Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem top {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (p0 : P ≠ 0) : ∃ (n : ℕ) (Q : MvPolynomial ι ℂ), Q ≠ 0 ∧
    Q.IsHomogeneous n ∧ ∀ y : ι → ℂ, (∀ s, eval (fun o => s * y o) P = 0) → eval y Q = 0 := by
  obtain ⟨n, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero (P.sum_homogeneousComponent.trans_ne p0)
  refine ⟨n, _, b, homogeneousComponent_isHomogeneous n P, fun y h => ?_⟩
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval y (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun s => (map_sum (Polynomial.evalRingHom s) _ _).trans (by
      rw [Polynomial.eval_zero, ← h s, ← congrArg (eval fun o => s * y o) P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.eval_monomial.trans (mul_comm _ _)).trans
        (w810138.w047994.w835049 (homogeneousComponent_isHomogeneous i P) (RingHom.id ℂ) s y).symm)
  simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 a] using congrArg (·.coeff n) this

def w743646 (f : ℕ → ℕ) : Prop := ∃ c, ∀ q, f q ≤ (q + 2) ^ c
theorem w743646.c (a : ℕ) : w743646 fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
theorem w743646.v011996 : w743646 fun q => q := ⟨1, fun q => by simp⟩
variable {f g : ℕ → ℕ}
theorem w743646.mul (h : w743646 f) (h' : w743646 g) : w743646 fun q => f q * g q :=
  let ⟨a, h⟩ := h; let ⟨b, h'⟩ := h'; ⟨a + b, fun q => (Nat.mul_le_mul (h q) (h' q)).trans_eq (pow_add _ _ _).symm⟩
theorem w743646.pow (h : w743646 f) (k : ℕ) : w743646 fun q => f q ^ k :=
  let ⟨a, h⟩ := h; ⟨a * k, fun q => (Nat.pow_le_pow_left (h q) k).trans_eq (pow_mul _ _ _).symm⟩
theorem w743646.add (h : w743646 f) (h' : w743646 g) : w743646 fun q => f q + g q :=
  let ⟨a, h⟩ := h
  let ⟨b, h'⟩ := h'
  ⟨a + 1 + (b + 1), fun q => by
    have k : ∀ a, (q + 2) ^ a ≤ (q + 2) ^ (a + 1) ∧ 2 ≤ (q + 2) ^ (a + 1) := fun a =>
      ⟨Nat.pow_le_pow_right (by omega) a.le_succ, le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero _)⟩
    exact (add_le_add ((h q).trans (k a).1) ((h' q).trans (k b).1)).trans
      ((Nat.add_le_mul (k a).2 (k b).2).trans_eq (pow_add _ _ _).symm)⟩

theorem w750059 : w120796 := fun ch _ w924829 w293545 w092225 cn w024069 w453116 cos sym w221899 w399938 D C c k wt ζ z y w942977 cm => by
  classical
  obtain ⟨A, _, _, R, τ, e, K, c₀, t, dom, loc, e0, fd, w317680, tt, ⟨I, hI⟩, sz⟩ := w399938 D C c k wt ζ z y w942977 cm
  replace w221899 := fun q α (h : w387423 D q α) => w221899 D C c k wt α h.1.1
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  simp only [hj] at sz w221899 ⊢
  generalize w128421 C c k = β at sz w221899 ⊢
  have w357546 : ∀ i, D.w387038 3 (k * 1) (w456816 C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : w295602 D.n ℝ → w902096 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (w902096 D).val.toRingHom
  have w514042 : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* A) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  obtain ⟨c₁, ord⟩ := w024069 A _ R dom loc _ _ I hI fun a => by
    obtain ⟨P, p0, v⟩ := w234091.w801962.rel w092225 w293545 three_pos dvd_rfl (w964983.v715206.w392110 ch w924829 c)
      (G := fun o => w456816 C (o.elim a I)) fun o => w357546 _
    obtain ⟨n, Q, q0, h, w⟩ := top p0
    exact ⟨n, Q, q0, h, (v840495 _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((w317680 _).2 fun x m =>
      (DFunLike.congr_fun (w514042 (Option.elim · a I) x) Q).trans (w _ (v x m))))⟩
  obtain ⟨c₂, w453116⟩ := w453116 K (C.r 3) fd
  have g1 := (((w743646.c 3).mul (w743646.v011996.pow 3)).pow (D.n ^ 2)).mul (.c (Fintype.card (w529675 C c)))
  have g2 := (w743646.c c₁).mul (((w743646.c j).mul ((w743646.c c₂).mul g1)).mul g1)
  refine ((((g2.add (((g2.add .v011996).add (.c 2)).pow c₀)).add (.c j)).add g1).add (.c 2)).pow c₂ |>.imp fun c₃ num q q0 => ?_
  obtain ⟨T, t1, t2, w823203⟩ := cos D q q0
  let b : ∀ α, w387423 D q α → w529675 C c → w902096 D := fun α h a => ⟨z • β α a, (w902096 D).smul_mem (w221899 q α h a).1 z⟩
  obtain ⟨S, s0, w542968⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c) ∧
      ∀ f, f ∈ S ↔ ∃ α h a, f = D.X.restrict (b α h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (w823203 _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((w221899 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  replace num := num q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, w964983.v276258 D γ (k * j) (b α h a).1 x = (b _ ((w823203 α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((w221899 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, w042049, w182631⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (w542968 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (w542968 _).2 ⟨_, (w823203 α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, w624511, w886459⟩ := w453116 A _ R ({g // w387423 D q g ∧ v481252 D g y = y} × w529675 C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) w042049 fun f =>
    (v362421 _ _ (hC id) (hX id) w042049 _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((w317680 _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (w514042 id x)).trans
        ((w182631 ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((w542968 _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    w624511, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : w902096 D → w902096 D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have w772004 : ∀ f x, (F f).1 x = p'.eval₂ (w059768 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', w407511, w762425⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (w059768 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (w542968 u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (w772004 _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (w542968 _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => w772004 _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, w260135, w645496, w239012⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨w085608, α, h, a, rfl⟩ := (w762425 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.w825404 (w964983.v930430 D γ) x ≠ 0 := fun x m => (w964983.P.w733844 cn (w234091.w380002.v905798 g) m).1
    refine (w762425 _).2 ⟨fun k => w085608 (funext fun x => ?_), _, (w823203 α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (w234091.w380002.v905798 g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * w430843 γ) ((w823203 α h).2 γ g) a)).1 x * _
    rw [w772004, w772004, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact v362421 _ _ (RingHom.ext_int _ _) (fun i => by simpa [w059768, w456816, w964983.v930430] using (w357546 i).2 γ g x x.2) w624511 _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : w902096 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((w762425 f).1 m).2; ⟨_, e⟩
  have m := (w762425 _).2 ⟨fun k => ne ((w772004 _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have w654577 : ∀ f f' : w902096 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((w317680 _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← w260135]
    refine (v840495 _ _ (hC id) (hX id) (w645496 0)).trans (congrArg _ ((w654577 _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (w514042 id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((w239012 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : R.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := w886459 (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : A), v362421 (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) w624511,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    w654577 (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (w645496 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact w172655.w126605 fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (w260135.trans_le (w407511.trans s0)))))))
  exact ((w762425 f).1 f1).1 ((hG f f1).trans (funext fun x => (w317680 _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))

end w581521.w624951.E
