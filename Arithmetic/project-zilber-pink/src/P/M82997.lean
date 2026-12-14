import P.M75002
import P.M87165
import P.M44305
import P.M25802
import P.M56490
import P.M42248
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w837530.C.w844347
open w581521 w175273 w175273.w892357 MvPolynomial Metric w581521.w234091.w544874
open w399838 (A w524132 w224615 w583508 w265480 w733626)
open w399838.w693945 (v665522 w220534 v381367 up)
open w175273.N (w704127 w287700 w965329 w938328 w748931)
open w175273.J (w403562 w583709 w902355)
open w581521.N.w082629 (w253539)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : w892357 g} {B' : w892357 g'} {F : ℕ → ℕ} {S : w911996} {D : w063846}

theorem v121055 {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (w228282.w334846.w829585 (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem w899648 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem w128656 (h : w753068 B R) (l : R ≤ R') : w753068 B R' :=
  ⟨w899648 h.1 l, w899648 h.2.1 l, w899648 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem w537592 (a : w481439) {y} (h : w583508 D R y) (b : w524132 R) (l : R ≤ R') : w583508 D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.w032616 _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem w752394 (a : w481439) (w057762 : w810138.N.w679189) (w779923 : w265480 F) (b : w524132 R) (l : g + r ≤ R) {T : w810138.w300491 (g + r)} (h : w056784.w334230 T) : w228282.w869835 (1 / F R) T := by
  have p : (0 : ℝ) < w810138.N.v040221 g := by unfold w810138.N.v040221; positivity
  have q : (w810138.N.v040221 g : ℝ) ≤ F R := Nat.cast_le.2 ((w056784.S.w517979 b (le_self_add.trans l)).trans (w029068 (m := 0) w779923 b le_rfl))
  exact ⟨h.1, (a.G.f.w079256 _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((w057762 g).2 _ h.2.1), h.2.2⟩
theorem w992543 (w779923 : w265480 F) (b : w524132 k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : w810138.w300491 (g + r)), w228282.w439201 U T < m ∧ w228282.w928543 U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (w175273.N.w529675 B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := w399838.w693945.ad b (v665522 b (w220534 b (by norm_num)) (v665522 b (j := 0) h1 h1)) (w220534 b (by norm_num))
  have w066881 := v665522 b (w399838.w693945.ad b (j := 0) h1 h1) (w399838.w693945.ad b (j := 0) h1 h1)
  have l1 := (w576097 w779923 k).le
  have w079641 := (w576097 w779923 (F k)).le
  have w583709 : w524132 (F (F k)) := b.trans (l1.trans w079641)
  have w894543 := ((up m1).trans (w779923.le k)).trans w079641
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (v665522 b (w399838.w693945.ad b (w399838.w693945.ad b m1 m1) (w220534 b (a := 2) (by norm_num)))
    (w220534 b (a := 3) (by norm_num)))).trans (w779923.le k), le_trans ?_
    ((up (w399838.w693945.ad b (v665522 b w066881 w066881) (v665522 b (v381367 h2) (v381367 h2)))).trans (w779923.le k)),
    (up (v665522 w583709 (v665522 w583709 (j := 0) w894543 w894543) (v665522 w583709 (j := 0) le_rfl (l1.trans w079641)))).trans (w779923.le _)⟩
  · have w575353 : w228282.w439201 U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : w228282.w928543 U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure w271790 (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, v811181 (j x) i' = o.elim (v811181 x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, v811181 (j x) i' = v811181 x i
theorem w438125 {x : ℂ → B.P r} (h : w676963 x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem w271790.w754461 {j : B.P r → B'.P r'} (h : w271790 j) {x : ℂ → B.P r} (u : w676963 x) : w676963 fun t => j (x t) := by
  have o : w810138.w750543 fun t => v811181 (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (w438125 u t m), (u.2.1 c).congr fun t m => w _ (w438125 u t m),
      (differentiableOn_const c).congr fun t m => w _ (w438125 u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (w438125 u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (w438125 u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem w092331 : w271790 fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : w481439) (b : w037870)
include a b
theorem w511658 {B₂ : w892357 (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : w234091.w028215 e) {s : B.P r} (hs : s ∈ B.X r) : w271790 (w403562 e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, v811181 (w403562 e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (w426023 e s.2 x.2) (e i) = _
    rw [w906657 q, w211931 q b.ch w253539 hs.2 w253539 m.2, w932835]
  have k' : ∀ i j, ∀ x ∈ B.X r, v811181 (w403562 e s x) (.inl (w228282.w573246 g r g r i, w228282.w573246 g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [v811181, w228282.v676901, w403562, w228282.w228578]
  refine ⟨fun x m => ⟨((a.l.w055765 g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((w902355 s.1 x.1).symm.trans ((congrArg (fun z => w583709 z.1) h).trans (w902355 _ _))) ((w878830 (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (w878830 (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (w228282.w573246 g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (w228282.w573246 g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : w436873) (rel : w243048) (w779923 : w265480 F) {κ β : Type} {θ : w295602 B.D.n ℝ → κ → ℂ} {𝔉 : w295602 B.D.n ℝ → Prop}
include l1 rel w779923
theorem v537254 (w079641 : w968803) {j : B.P r → B'.P r'} (w874362 : w271790 j) (w601501 : w524132 k) (raw : v834915 r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (w228282.w247873 g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, w299695.w042895 Set.univ (F k) (f i)) (hT : ∀ p ∈ T, w056784.w334230 p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ w668408 (l p) (j p) ∧
      (∀ i, eval (w228768 (w228282.co M) θ p) (f i) = 0) ∧ ∃ v, w704127 (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, w676963 x ∧ x 0 = p ∧ j p ∈ v460018 (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (w228768 (w228282.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, w496948 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ v460018 𝔨 (j p)) →
        w810138.w890648 (1 + w457948 (𝔨 ⊓ l p') (j p)) fun t => v811181 (x t) := by
  obtain ⟨m, hm, m1, w066881, w894543⟩ := w992543 w779923 w601501 h1 h2
  obtain ⟨μ, T', s1, s2, w624511⟩ := w228282.N.w546767 (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => w965329 (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast w894543) (by positivity)) hc)
  obtain ⟨L, Q, w087246, w105579⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using w874362.co
  choose w hw using w874362.back
  choose Q' u1 w780697 using fun i => v121055 (τ := w175273.N.w529675 B' r' ⊕ w228282.v297605 (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have w991243 : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (v811181 x)) (Q' i) = 0) ↔ w287700 (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [w780697 i _ (Sum.elim d (v811181 (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (w105579 d _ (w874362.mem x m))
  choose! v w573381 using fun p m => (hT p m).2.2.2.2.2
  have w450000 : 0 < k := lt_of_lt_of_le (by norm_num) w601501
  have w456038 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 w450000
  have w475049 : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos w450000 e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, w080042, w773159, w126696⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos w450000 e0)
    ((up (v665522 w601501 (j := 0) le_rfl e1)).trans (w779923.le k)) w066881 (one_le_mul_of_one_le_of_one_le w456038 (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((w087246 i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, w823203, w748634, w874698, _⟩ := hT p (s1 m)
      ⟨t1, t2, w874698, (w991243 _ p w823203).2 (s2 p m ▸ (w938328 a b (w573381 p (s1 m)) w748634 (w874362.mem p w823203)).2 w748634), (w573381 p (s1 m)).w236842⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le w456038
        ((div_le_one (by linarith)).2 w475049)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) w624511)
  obtain ⟨t1, t2⟩ := w748931 a b l1 w079641 (w573381 p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (w874362.w754461 r1) r2 w080042 w773159 fun t m =>
    (s2 p' hp').symm ▸ (w991243 _ _ (w438125 r1 t m)).1 (w126696 t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (w126696 t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (w438125 r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem v512875 (rw : w596875 F S) (lv : w056784.v080436 6 g M) {i : w529675 g M} (w785716 : w863139 i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ w733626 F R ∧ v834915 i.r M i.B ((S.C i.B.D).θ M) (w583508 i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := w805401 (m := 0) (n := 3) w779923 (by norm_num) R
  exact ⟨(up (w399838.w693945.ad w785716.2.1.1 (j := 0) le_rfl le_rfl)).trans (w779923.le R), (w576097 w779923 _).le, l, Nat.cast_le.2 (w805401 (m := 5) (n := 99) w779923 (by norm_num) R),
    rw g M lv _ _ _ ⟨w785716.1.1.1.trans l, w785716.1.1.2.trans l⟩ (w899648 w785716.2.1 l)⟩
variable (w057762 : w810138.N.w679189) (rw : w596875 F S) (dt : w669432 F)
include w057762 rw dt
theorem w850911 (w079641 : w968803) : w928044 (w733626 F) S := fun g M lv i _ R w785716 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, w624511, w886459, w407511⟩ := v512875 w779923 rw lv w785716
  have w774495 := w785716.2.1.1
  have h1 := w785716.1.1.2
  have h2 := w785716.2.2.2.1.2.1.1
  exact v537254 a b l1 rel w779923 w079641 w092331 (w774495.trans (by omega)) w407511 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans w624511, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, w823203, w748634, w874698⟩ := hT p m
      ⟨t1, w537592 a t2 w774495 w624511, ⟨t1.1, t2.choose_spec.2.1⟩, w823203, w874698, dt g _ _ _ (by omega) (w128656 w785716.2 (by omega)) N _ p n1 (w752394 a w057762 w779923 w774495 h1 t1)
        (w537592 a t2 w774495 (by omega)) w823203 w748634⟩) ((mul_le_mul_of_nonneg_right w886459 (by positivity)).trans_lt hc)
theorem w909882 (w079641 : w968803) (w293067 : C.w644555 F) : w802649 (w733626 F) S := fun g M lv i _ R w785716 B₂ e₂ s q w537118 w630743 w367541 e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, w624511, w886459, w407511⟩ := v512875 w779923 rw lv w785716
  have w774495 := w785716.2.1.1
  have h1 := w785716.1.1.2
  have h2 := w537118.2.2.1.2.1.1
  exact v537254 a b l1 rel w779923 w079641 (w511658 a b q ⟨w630743.1, w367541.choose_spec.2.1⟩) (w774495.trans (by omega)) w407511 (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans w624511, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, w823203, w748634, w874698⟩ := hT p m
      ⟨t1, w537592 a t2 w774495 w624511, ⟨t1.1, t2.choose_spec.2.1⟩, w823203, w874698, dt _ _ _ _ (by omega) (w128656 w537118 (by omega)) N _ (w403562 e₂ s p) n1
        (((a.l.w055765 g _ g _).1 _ _).2.1 _ (w752394 a w057762 w779923 w774495 h1 w630743) (w752394 a w057762 w779923 w774495 h1 t1)) (w293067.1 _ _ _ e₂ R _ _ q w785716.2.1 w785716.2.1 w367541 t2) w823203 w748634⟩)
    ((mul_le_mul_of_nonneg_right w886459 (by positivity)).trans_lt hc)
theorem w608327 (fx : w930873) : w563189 (w733626 F) S := fun g M lv i _ R w785716 l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, w624511, w886459, w407511⟩ := v512875 w779923 rw lv w785716
  have w774495 := w785716.2.1.1
  have h1 := w785716.1.1.2
  have h2 := w785716.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, w823203, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 w823203).1
  obtain ⟨v, w573381⟩ := dt g _ _ _ (by omega) (w128656 w785716.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (w752394 a w057762 w779923 w774495 h1 t1)
    (w537592 a t2 w774495 (by omega)) w823203 sz
  obtain ⟨m, hm, m1, -⟩ := w992543 (B := i.B) (r := i.r) (k := F (F R)) w779923 (w774495.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, w087246, w105579⟩ := rel g i.r i.B (w965329 l p)
  choose Q' u1 w780697 using fun c => v121055 (τ := Empty ⊕ w228282.v297605 (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have w991243 : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (v811181 x)) (Q' c) = 0) ↔ w668408 l x := fun d x m =>
    ((forall_congr' fun c => by rw [w780697 c _ (Sum.elim (fun c => (v c : ℂ)) (v811181 x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (w105579 _ x m)).trans (w938328 a b w573381 w823203 m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, w126696⟩ := w407511 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) w774495) w624511) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans w624511, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((w087246 c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, w823203, w748634⟩ := hT p m
      ⟨t1, w537592 a t2 w774495 w624511, fun k => w748634.2 _ k.2, (w991243 _ p w748634.1).2 w823203, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (w576097 w779923 _).le).trans w886459).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨w438125 r1 t m, fun P k => (w126696 t m).1 ⟨P, k⟩⟩, (w991243 _ _ (w438125 r1 t m)).1 (w126696 t m).2⟩⟩
omit rel w779923 rw dt in
theorem w203253 (w079641 : w968803) (F : ℕ → ℕ) (S : w911996) : w879594 F S := fun rel w779923 rw w293067 dt =>
  ⟨w850911 a b l1 rel w779923 w057762 rw dt w079641, w909882 a b l1 rel w779923 w057762 rw dt w079641 w293067⟩
end w837530.C.w844347
