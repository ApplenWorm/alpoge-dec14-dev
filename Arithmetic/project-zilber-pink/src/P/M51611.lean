import P.M06183
import P.M03544
import P.M74775
import P.M57578

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v129527
open Matrix MvPolynomial w581521 w581521.w063846 w581521.H w693945
open w581521.w624951 hiding w123946
open w399838.H (Le)
open w810138.w250134 (w153745 w059768)
open w581521.w964983.P (w902096)

def w829213 (b : ℕ) (f : ℕ → ℕ) : Prop := ∀ q, f q ≤ (q + 2) ^ b
section
variable {R j k : ℕ} {f g : ℕ → ℕ}
theorem w246777 {a : ℕ} (h : a ≤ A j R) : w829213 (A j R) fun _ => a := fun q =>
  h.trans (Nat.lt_pow_self (by omega)).le
theorem w832526 (B : w524132 R) : w829213 (A j R) fun q => q := fun q =>
  (Nat.le_add_right q 2).trans (Nat.le_self_pow (by have := w693945.w220534 (j := j) B (show 1 ≤ 65536 by norm_num); omega) _)
theorem w061876 (h : w829213 (A j R) f) (e : j ≤ k) : w829213 (A k R) f := fun q =>
  (h q).trans (Nat.pow_le_pow_right (by omega) (w693945.w743159 e))
theorem w207122 (B : w524132 R) (h : w829213 (A j R) f) (h' : w829213 (A j R) g) : w829213 (A (j + 1) R) fun q => f q * g q := fun q =>
  (Nat.mul_le_mul (h q) (h' q)).trans ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (w693945.ad B le_rfl le_rfl)))
theorem w121533 (B : w524132 R) (h : w829213 (A j R) f) (m : ℕ) (hm : m ≤ A j R) : w829213 (A (j + 1) R) fun q => f q ^ m := fun q =>
  (Nat.pow_le_pow_left (h q) m).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) (w693945.v665522 B le_rfl hm)))
theorem w463671 (B : w524132 R) (h : w829213 (A j R) f) (h' : w829213 (A j R) g) : w829213 (A (j + 1) R) fun q => f q + g q := fun q =>
  (Nat.add_le_add (h q) (h' q)).trans ((by rw [pow_succ', ← two_mul]; exact Nat.mul_le_mul_right _ (by omega) :
    (q + 2) ^ A j R + (q + 2) ^ A j R ≤ (q + 2) ^ (A j R + 1)).trans
      (Nat.pow_le_pow_right (by omega) (w693945.ad B le_rfl (w693945.w220534 B (by norm_num)))))
end

theorem w913584 {z : ℂ} {R R' : ℕ} (l : R ≤ R') (h : w399838.w123946 R z) : w399838.w123946 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem w884906 {α : Type} [v405338 ℂ α] {R R' : ℕ} {S : α → Prop} (l : R ≤ R') (h : w671894 R S) : w671894 R' S :=
  fun w a w' a' e => h w a w' a' fun P Q p q =>
    e P Q ⟨p.1.trans l, fun m => w913584 l (p.2 m)⟩ ⟨q.1.trans l, fun m => w913584 l (q.2 m)⟩

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem w474503 {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem w161513 {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : w524790 j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [w474503 Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem w647674 (ch : w581521.N.w722121) (w924829 : w581521.F.w311857) (w293545 : w581521.F.w982208) (w092225 : w581521.w964983.w388141) (cn : w581521.w964983.w731612)
    (cos : w581521.w624951.w865193) (sym : w581521.w624951.w190434) (w221899 : w581521.w624951.w989057) (w399938 : w399838.w624951.w332746) (rel : w399838.w624951.w243048) (w024069 : w399838.w624951.w846463)
    (w453116 : w399838.w624951.w475849) : w399838.w624951.w933428 := fun D C c k wt R ζ z y α w513829 w685942 => by
  classical
  have B : w524132 R := w513829.sd.1.1
  have hn : D.n ≤ A 0 R := w513829.sd.1.2.1.1
  have hr : c.N + k + C.r 3 ≤ R := w513829.sd.2.2.2
  obtain ⟨Ω, _, _, w608293, τ, e, K, c₀, t, dom, loc, e0, ⟨w776711, hc₀⟩, w317680, tt, ⟨I, hI⟩, sz⟩ := w399938 D C c k wt R ζ z y α w513829
  replace w221899 := fun q g (h : w387423 D q g) => w221899 D C c k wt g h.1.1
  have h1 : c.N + 1 ≤ A 1 R := w693945.ad (j := 0) B (show c.N ≤ R by omega) (w693945.w220534 B (by norm_num))
  have hk : k ≤ A 1 R := w693945.v381367 (show k ≤ R by omega)
  have hr1 : C.r 3 ≤ A 1 R := w693945.v381367 (show C.r 3 ≤ R by omega)
  have w627974 : (c.N + 1) * k + 1 ≤ A 3 R := w693945.ad B (w693945.v665522 B h1 hk) (w693945.w220534 B (by norm_num))
  have hIR : Fintype.card (w529675 C c) ≤ A 3 R := by
    simp only [w529675, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact w693945.v665522 B (w693945.w857491 B hr1 h1) (w693945.v665522 B h1 hr1)
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  rw [hj] at w627974
  simp only [hj] at sz w221899 ⊢
  generalize w128421 C c k = β at sz w221899 ⊢
  have w357546 : ∀ i, D.w387038 3 (k * 1) (w456816 C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : w295602 D.n ℝ → w902096 D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (w902096 D).val.toRingHom
  have w514042 : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* Ω) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  have cone : w915899 (w767558 D (C.θ 3)) := fun p ⟨x, m, s, s0, hp⟩ s' w096902 =>
    ⟨x, m, s' * s, mul_ne_zero w096902 s0, by rw [hp, smul_smul]⟩
  obtain ⟨c₁, hc₁, ord⟩ := w024069 Ω _ w608293 dom loc _ (fun i => e * τ (t i)) I (A 21 R) (w693945.w641148 B)
      (w693945.v381367 (by simp only [Fintype.card_fin]; omega)) hI fun a => by
    obtain ⟨P, p0, v⟩ := w234091.w801962.rel w092225 w293545 three_pos dvd_rfl (w964983.v715206.w392110 ch w924829 c)
      (G := fun o => w456816 C (o.elim a I)) fun o => w357546 _
    obtain ⟨e', w681963, Q, q0, h, w⟩ := rel (Fin (C.r 3)) (Option (Fin (c.N + 1))) (w767558 D (C.θ 3)) (Option.elim · a I) (A 1 R)
      (w693945.w641148 B) (le_trans (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
        (w693945.ad (j := 0) B (le_refl R) (w693945.w220534 B (show 2 ≤ 65536 by norm_num))))
      (w884906 (w693945.v381367 (j := 1) le_rfl) w685942) cone ⟨P, p0, by rintro _ ⟨x, m, s, -, rfl⟩; exact v x m s⟩
    exact ⟨e', w681963.trans_eq w693945.w400815, Q, q0, h, (w474503 _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((w317680 _).2 fun x m =>
      (DFunLike.congr_fun (w514042 (Option.elim · a I) x) Q).trans (w _ ⟨x, m, 1, one_ne_zero, (one_smul ℂ _).symm⟩)))⟩
  obtain ⟨c₂, hc₂, w453116⟩ := w453116 (A 250 R) K (C.r 3) (w693945.w641148 B) w776711 (w693945.v381367 (by omega))
  have w431313 : c₁ ≤ A 51 R := hc₁.trans_eq w693945.w400815
  have w398000 : c₂ ≤ A 280 R := hc₂.trans_eq w693945.w400815
  have w303567 : w829213 (A 282 R) fun q => 3 * q ^ 3 :=
    w207122 B (w246777 (w693945.w220534 B (by norm_num))) (w121533 B (w832526 B) 3 (w693945.w220534 B (by norm_num)))
  have g1 : w829213 (A 284 R) fun q => (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c) :=
    w207122 B (w121533 B w303567 _ (w693945.up (w693945.w857491 B hn (w693945.w220534 B (by norm_num))))) (w246777 (w693945.up hIR))
  have g2 : w829213 (A 288 R) fun q => c₁ * (j * (c₂ * ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c))) *
      ((3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c))) :=
    w207122 B (w246777 (w693945.up w431313)) (w207122 B (w207122 B (w246777 (w693945.up w627974)) (w207122 B (w246777 (w693945.up w398000)) g1))
      (w061876 g1 (by norm_num)))
  have w731638 := w121533 (j := 295) B (w463671 (j := 294) B (w463671 (j := 293) B (w463671 (j := 292) B
    (w463671 (j := 291) B (w061876 g2 (by norm_num)) (w121533 (j := 290) B (w463671 (j := 289) B
      (w463671 (j := 288) B g2 (w832526 B)) (w246777 (w693945.w220534 B (by norm_num)) : w829213 (A 289 R) fun _ => 2)) c₀ (w693945.up hc₀)))
    (w246777 (w693945.up w627974) : w829213 (A 292 R) fun _ => j)) (w061876 g1 (by norm_num)))
    (w246777 (w693945.w220534 B (by norm_num)) : w829213 (A 294 R) fun _ => 2)) c₂ (w693945.up w398000)
  refine ⟨A 296 R, w693945.w743159 (by norm_num), fun q q0 => ?_⟩
  obtain ⟨T, t1, t2, w823203⟩ := cos D q q0
  let b : ∀ g, w387423 D q g → w529675 C c → w902096 D := fun g h a => ⟨z • β g a, (w902096 D).smul_mem (w221899 q g h a).1 z⟩
  obtain ⟨S, s0, w542968⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c) ∧
      ∀ f, f ∈ S ↔ ∃ g h a, f = D.X.restrict (b g h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (w823203 _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((w221899 q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  have num := w731638 q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (w529675 C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, w964983.v276258 D γ (k * j) (b α h a).1 x = (b _ ((w823203 α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((w221899 q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, w042049, w182631⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (w542968 f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (w542968 _).2 ⟨_, (w823203 α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, w624511, w886459⟩ := w453116 Ω _ w608293 ({g // w387423 D q g ∧ (v481252 D g y = y ∧ v593690 (w871030 R) q α g)} × w529675 C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) w042049 fun f =>
    (w161513 _ _ (hC id) (hX id) w042049 _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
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
    exact w161513 _ _ (RingHom.ext_int _ _) (fun i => by simpa [w059768, w456816, w964983.v930430] using (w357546 i).2 γ g x x.2) w624511 _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : w902096 D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((w762425 f).1 m).2; ⟨_, e⟩
  have m := (w762425 _).2 ⟨fun k => ne ((w772004 _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have w654577 : ∀ f f' : w902096 D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((w317680 _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← w260135]
    refine (w474503 _ _ (hC id) (hX id) (w645496 0)).trans (congrArg _ ((w654577 _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (w514042 id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((w239012 ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : w608293.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := w886459 (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : Ω), w161513 (eval₂Hom (Int.castRingHom Ω) fun o => e * τ (t o))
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


end w399838.w624951.v129527
