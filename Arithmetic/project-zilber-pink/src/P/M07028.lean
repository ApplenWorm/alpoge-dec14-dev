import P.M79389
import P.M44305
import P.M83979
import P.M31104
import P.M49224

set_option autoImplicit false
noncomputable section
namespace w837530
open w175273 w581521 w581521.L w175273.w892357 w810138.F w175273.w014075 MvPolynomial Module Matrix
open w810138 (w478944)
open w399838 (w524132 w123946 w224615 w733626)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w803302 (x : w037870) (w883369 : w234091.w792789) {D : w063846} {c N' : ℕ} (hN : ∀ (U V : w508236 D.n) y, D.w496948 U y → D.w496948 V y → D.w496948 (U ⊔ V) y →
    (∃ n ≤ c, D.v699124 U n) → (∃ n ≤ c, D.v699124 V n) → ∃ n ≤ N', D.v699124 (U ⊔ V) n) {U : w508236 D.n} {y y' t} (h : D.w496948 U y)
    (s : D.v460018 U y ⊆ D.v460018 (D.v804134 y) y) (w : y' ∈ D.v460018 U y) (p : w234091.w290982 D U t y') (w807418 : ∃ n ≤ c, D.v699124 U n) (w942729 : H.v721114 D y' c) :
    ∃ V, D.w496948 V y ∧ D.v460018 V y ⊆ D.v460018 (D.v804134 y) y ∧ D.w457948 U y < D.w457948 V y ∧ ∃ n ≤ N', D.v699124 V n := by
  obtain ⟨V, m, v0, v1, v2, v3, w490815⟩ := w942729
  have h' := w021238 h w
  have nm := w115923 (w958473 h.1)
  have am := ((x.w811016 D _ y).1 (w958473 h.1)).1 y' (s w)
  have w951490 : V ≤ D.v804134 y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.w496948 (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, w747348, b', w583709, rfl⟩ := Submodule.mem_sup.1 hb
      rw [w512220, add_mulVec, mulVec_add, mulVec_add, w605519 a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b w747348) (neg_mem (w863841 h' b' (v2 w583709) a a1))))
        (add_mem (Submodule.mem_sup_left (w863841 h' a' (v2 a2) b w747348)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' w583709)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [w969224, mulVec_add, w384980]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.w496948 (U ⊔ V) y := w021238 k ⟨h.1, w156905.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', w555327 x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k w807418 ⟨m, by exact_mod_cast w490815, v3⟩⟩
  · obtain ⟨a, a1, b, w747348, rfl⟩ := Submodule.mem_sup.1 (w384980.le hz.1)
    rw [← neg_mem_iff, ← w769347 h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (w948242 h nm (w975437 x h nm s) ⟨w922871 h.2.2 _ (w922871 h.2.2 a a1), _, rfl⟩)
      (w922871 nm.2.2 _ (w922871 nm.2.2 b (w156905.2 w951490 w747348)))
  · have e := ((x.w497427 D U y' h').2.1 _ k (w965465 le_sup_left)).2 (((w098722 k' w.1).trans le).trans (w098722 h' h.1))
    have w654060 := ((x.w485162 D V y').2 v1).2.2 U y' h' ((w965465 le_sup_right).trans e.ge)
    have w525304 := w860166.1 ((((w883369 D).2 y' w.1).1 _).2 (p.2 _ p.1 (w567354 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := w922871 (W := ⊥) (fun a ha => p.2 a (w654060 ha) (w525304 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← w769347 w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem w899648 {D : w063846} {R R' : ℕ} (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem w128656 {g : ℕ} {B : w892357 g} {R R' : ℕ} (h : w753068 B R) (l : R ≤ R') : w753068 B R' :=
  ⟨w899648 h.1 l, w899648 h.2.1 l, w899648 h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem w262448 {g M : ℕ} {a : w529675 g M} {R R' : ℕ} (h : w863139 a R) (l : R ≤ R') : w863139 a R' := ⟨w056784.P.w084988 h.1 l, w128656 h.2 l⟩
theorem w211349 {n : ℕ} (h : 0 < n) : w123946 n (w810138.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, w810138.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem w542417 (h0 : w228282.w642562.v019152) {S : w014075} {R c c' : ℕ} (h : w837616 S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : w837616 S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 w887069 => (h μ hμ 𝒢 g a d H t p hp a1 a2 w887069).imp (fun ⟨k, n, y, w223984, y2, w501625⟩ => ⟨k, n, y, w223984, y2,
    w501625.trans (pow_le_pow_right₀ (by linarith [(w056784.P.w273801 h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, w747348, w583709, w462446⟩ => ⟨σ, q, w747348, w583709, m q w462446⟩

structure w611616 {g M : ℕ} (b : w529675 g M) {E' E₂ : w063846} {e' : Fin b.B.w878712.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : w234091.w028215 e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 w271382 : w810138.Lie (g + b.r))
  w200115 : w228282.Sub b.r
  w056375 : w228282.v974137 g b.r M w200115
  t : w295602 b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  w104601 : w056784.w323743 w056375 c
  sc : Sc h e₂ l 𝔮 w271382 w200115 t c
  w113447 : w161820 b.𝔲 n l x
  q : w228282.w668408 𝔮 x.1
abbrev w611616.w899098 {g M : ℕ} {b : w529675 g M} {E' E₂ : w063846} {e'} (h : w234091.w028215 (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : w611616 b h e₂ R) : w529675 g M :=
  ⟨b.r, j.w200115, j.w056375, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem w787558 (a : w481439) (x₀ : w037870) (y₀ : w281848) (w314679 : w399875.w191386) (w318025 : w262357) (w749342 : w432984) (l1 : w436873) (w544947 : w918717) (sg : w511574) (w633310 : w823841)
    (w097175 : w740358.w282578 9) (rel : w740358.w954978 9) (w579066 : w740358.w176406 9) (al : w740358.w809032 9) (am : w228282.w824166 9) (w043570 : ∀ g M, w056784.v080436 9 g M → 3 ∣ M) : w923946 := by
  rintro w620623 Φ S w322294 ⟨pd, mk, w112504, w883421, w470628, w425735, fac, w365333⟩ g M lv b fb R₀ w125200
  have w779923 := w322294.w779923.tow265480
  have w391106 := y₀.conj
  have h3 := w043570 g M lv
  have M0 := lv.1
  have lF := fun x => (w576097 w779923 x).le
  obtain ⟨E', e', h, w392112⟩ := pd _ _ R₀ w125200.2.2.1 w125200.2.2.2.1
  obtain ⟨E₂, e₂, h₂, w770008⟩ := pd _ _ _ (w899648 w125200.2.2.2.1 (lF _)) w392112
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at w770008
  replace w392112 := w899648 w392112 ((lF _).trans hR.ge)
  have w785716 := w262448 w125200 (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨w641148, w202300⟩ := w056784.P.w208754 lv w785716.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R w785716
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : w611616 b h e₂ R, w863139 (j.w899098 h) j.c := fun j => ⟨j.w104601, w128656 (B := b.B.up h) ⟨w785716.2.2.2.1, w785716.2.2.1, w392112, w785716.2.2.2.2⟩ j.le⟩
  choose s2 w287700 w624511 w886459 using fun j : w611616 b h e₂ R =>
    w981778 a x₀ w318025 w749342 l1 w544947 sg w633310 w097175 rel w579066 al lv h3 h₂ fb (f (j.w899098 h)) j.w113447.1 j.q j.w113447.2.1 j.sc
  replace w097175 := w097175 g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : w529675 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have w652000 : ∀ (b : w529675 g M) (φ : w417289 S b), ∀ x ∈ b.B.X b.r, φ.v657442.sd x + finrank ℚ b.𝔲 = w457948 (w240665 b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : w529675 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, x ∈ b.B.X b.r ∧ w457948 (w240665 b.𝔲 x) x = w457948 (w240665 b.𝔲 p) p ∧
      w228282.w457948 (w228282.w240665 b.𝔲 x.1) x.1 = w228282.w457948 (w228282.w240665 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.v687841 x) = b.B.E.sd (b.B.v687841 p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.v413950 c p → b.v413950 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := w228282.w822929 a.l u
    have d := w912113 x₀.lv _ h3 v
    have t := (w707494 (𝔲 := b.𝔲) a x₀ w749342 i d).1 p hp
    exact ⟨t.1, (w031880 w749342 l1 b.𝒟.symm i d hp).2.2, ((w228282.w120770 a.G a.l i (w228282.w905032 a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      w401811 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (w167992 a b.𝒟.symm i) (w856044 x₀ w314679 d)⟩
  have w321856 : ∀ (b : w529675 g M) (σ : ℂ ≃+* ℂ) p p₁, σ (w810138.ex (1 / (2 * M ^ 2))) = w810138.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      v089376 (b.B.X b.r) (b.θ S) σ p p₁ → w228282.w457948 (w228282.w240665 b.𝔲 p₁.1) p₁.1 = w228282.w457948 (w228282.w240665 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ w617143 w020316 ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := w357994 (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [w228768, map_mul] at h; exact h) (b.𝒟.v164908 h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.w913482 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ w617143).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := w228282.v974137.w090634 a.l (D := b.𝒟) (am _ _ _) h1.1
    have w694113 := w228282.v974137.w090634 a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, w838305⟩ := (S.C b.B.D).ex M σ M0 h3 w020316
    obtain ⟨y, w, m1, w066881⟩ := x1 _ h1.2
    obtain ⟨-, w223984, s, s0, y2⟩ := w838305 _ _ _ m1 w066881
    obtain ⟨s', w906271, w501625⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y w223984 _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero w906271 (inv_ne_zero s0), by
      rw [y2, w501625, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨w694113.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, w401811 x₀ (((x₀.lv _ M).1 δ).1 d).1 w223984, (w391106 S _ σ _ _ _ m1).1]⟩
  let G := fun (j : w611616 b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ w059429 M {p}, ∃ x' ∈ w059429 (B := b.B.up h) M {p'}, w228282.w668408 j.𝔮 x.1 ∧ w812906 j.l j.w271382 j.t x x' ∧ w161820 b.𝔲 j.n j.l x
  have w537040 : ∀ c n l, R ≤ c → w117227 l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, w161820 b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, w731638, w969539, w120277⟩
    obtain ⟨𝔟, 𝔮, w271382, w200115, w056375, t, w087246, w105579, w358612, w862949, w343697⟩ := w470628 g M (lv.mono (by norm_num) le_rfl) b fb c (w262448 w785716 lc) E' E₂ e' h e₂ h₂
      (w899648 w392112 lc) (w899648 w770008 lc) l x g1 g2 sz
    have nb : w228282.w496948 𝔟 x.1 := (((a.l.w556812 g b.r).2.2 _ w087246.1).2.2.2.1 𝔟 fun A h => w087246.2.1 A (w343697.sl.le.1 h)).2 ((w087246.w731507 a.l).trans w343697.sl.le.2.1)
    have w113447 : w161820 b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, w105579, w358612.le.trans w731638, w969539, by
      rw [← w120277, le_antisymm ((w228282.w875499 a.l g1.1 nb w358612.ge).trans (w228282.w177861 inf_le_right _))
        ((w228282.w875499 a.l nb g1.1 w358612.le).trans (w228282.w177861 inf_le_right _))]⟩
    let j : w611616 b h e₂ R := ⟨_, n, _, 𝔮, w271382, w200115, w056375, t, x, lc.trans (lF c), w862949, w343697, w113447, w087246⟩
    obtain ⟨x', w⟩ := (s2 j x w113447.1 w087246).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', w884074 rfl, w087246, w, w113447⟩
  have w586492 : ∀ p ∈ b.B.X b.r, w161820 b.𝔲 (finrank ℚ b.𝔲) (w228282.v482476 g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := w396689 n.2
    have z : finrank ℝ ↥(w398963 (⊥ : w508236 b.B.E.n) ⊓ b.B.E.pp (b.B.v687841 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (w954655.trans (finrank_bot _ _)).le
    have m := (((a.l.w556812 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, w228282.w208748 le_sup_right _, w965465 bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (w287700 j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → w478944 (b.θ S p) (b.θ S q) →
      w478944 ((j.w899098 h).θ S p') ((j.w899098 h).θ S q') → (w287700 j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', w906271, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (w287700 j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((w287700 j).mem _ _ r).1 p' ((w287700 j).mem _ _ r).2.1 s s' s0 w906271).2 r P u)
  have w613781 : ∀ (b : w529675 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, w478944 (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((w097175 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (w253176 (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, w478944 x y → w478944 x z → w478944 y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', w906271, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero w906271 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have w057762 : ∀ j, w283858 (w287700 j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, w823203, w731930⟩ := j.sc.two
    have := w425735 g M lv b fb j.c (w262448 w785716 j.le) _ j.w056375 (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (w899648 w770008 j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (w823203 Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (w886459 j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (w731930 x x').2 q, ptr (w613781 b p hp x u) c1, ptr (w613781 (j.w899098 h) p' hp' x' u') c2⟩
    have k' := (w731930 z z').1 k
    exact ⟨z, z', (w886459 j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, w884074 rfl, z', w884074 rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ w733626 Φ y := fun u => u.trans (w805401 (m := 5) (n := 99) w779923 (by norm_num) _)
  refine ⟨w611616 b h e₂ R, fun j => (f (j.w899098 h)).v657442, w287700, G, w611616.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), w057762 j,
    fun R' l => w542417 a.h0 (w365333 g M (lv.mono (by norm_num) le_rfl) _ _ R' (w262448 (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := w537040 R _ (w228282.v482476 g b.𝔲, ⊥) le_rfl ⟨w228282.w334846.w860859 a.l g w785716.1.2.2.2, 1, le_trans (by norm_num) w641148, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (w884074 rfl) (w586492 p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.w113447.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := w299695.E 1 R) ?_ ((w029068 (m := 0) w779923 w641148 le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact w299695.w938564 w641148 (w299695.Le.mono (j := 2) (w299695.Le.add (w299695.Le.mul (w299695.Le.v570375 w785716.1.1.2) (w299695.Le.v570375 w785716.1.1.2)) (w299695.Le.v570375 w785716.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, w560602⟩ => ⟨𝔫, a1, a2, a3, w228282.w622667 w560602 l'⟩)
      fun ⟨U, Y, a1, a2, a3, w560602, w531508⟩ => ⟨U, Y, a1, a2, a3, w560602, w531508.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, w731638, w969539, -⟩
    refine ⟨(w886459 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨w253539, w223984, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ w223984 (inv (j.w899098 h) p' hp' x' v).2.1 (w652000 (j.w899098 h) _ p' hp') (w652000 b fb p hp)
      (w544947 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x w253539)).1).2.2.2.1 fun z q => ⟨w731638 q.1, w969539 q.2⟩) (s2 j x g1 q).1 (w624511 j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, w731638, w969539, w120277⟩ c1 c2
    have w975828 := le_refl (Φ j.c)
    have w678004 : σ (w810138.ex (1 / (2 * M ^ 2))) = w810138.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (w802943 (w211349 (n := 2 * M ^ 2) (by positivity)) (((w299695.w938564 w641148 (w299695.Le.mono (j := 3) (w299695.Le.mul w299695.Le.v952775
        (w299695.Le.pow (w299695.Le.v570375 w202300) w299695.Le.v952775)))).trans (w029068 (m := 0) w779923 w641148 le_rfl)).trans (w779923.mono j.le)))
      exact_mod_cast this
    have w763863 := hσ _ (w802943 (w322294.nm.nm _ M R w785716.2.1 ⟨M0, h3, w202300⟩).ζ (w779923.mono j.le))
    have w640571 := hσ _ (w802943 (w322294.nm.nm _ M R w785716.2.2.2.1 ⟨M0, h3, w202300⟩).ζ (w779923.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (w886459 j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := w057762 j () (b.θ S p, (j.w899098 h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.w899098 h).θ S p') (fun P Q u1 w780697 => by
        have ev : ∀ P, w399838.v071449 (Φ j.c) P → w399838.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.w899098 h).θ S p') P = σ (w399838.ev (b.θ S p, (j.w899098 h).θ S p') P) :=
          fun P u => by
            rw [w399838.ev, w399838.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q w780697)).symm) ⟨p, p', (w886459 j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have w785338 : ∀ {κ : Type} (x : κ → ℂ), w478944 x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (w785338 _)) c1.2.2) (ptr (ptr d2 (w785338 _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨w277002, -, w747348, w583709, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : w228282.w457948 (w228282.w240665 j.w200115 x'.1) x'.1 = w228282.w457948 (w228282.w240665 j.w200115 p'.1) p'.1, -, w560602 : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.w899098 h) p' hp' x' v
    obtain ⟨-, -, w462446 : w228282.w457948 (w228282.w240665 j.w200115 y'.1) y'.1 = w228282.w457948 (w228282.w240665 j.w200115 p₁'.1) p₁'.1, -, w810668 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.w899098 h) p₁' c2.2.1 y' v'
    have d1 := (w321856 b σ _ _ w678004 w763863 c1).1
    obtain ⟨d2 : w228282.w457948 (w228282.w240665 j.w200115 p₁'.1) p₁'.1 = w228282.w457948 (w228282.w240665 j.w200115 p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      w321856 (j.w899098 h) σ _ _ w678004 w640571 c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (w802943 u ((w779923.mono j.le).trans w975828))) _ _ c1
    have w485701 := (w391106 S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨w694113, w033666, -⟩ := a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have w574061 := q.w796677 a.l q'
    have w727708 := w.2.2.1.w796677 a.l w'.2.2.1
    have w586233 : _ ≤ w228282.w457948 (_ ⊓ w228282.w240665 b.𝔲 x.1) x.1 := w228282.w875499 a.l g1.1 ((ad b x a0).1.w831843 a.l) w731638
    have f1 := (w544947 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (w544947 g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have w207706 := w975437 x₀ g1.2 (w115923 (w958473 g1.2.1)) w969539
    have w816711 := w098722 g1.2 w'.1.2.1
    have w337210 := w098722 w'.1.2 g1.2.1
    exact ⟨((a.l.w077218 g b.r _ _ w'.1.1).2.2.2.1 (w228282.w240665 b.𝔲 y.1) ((ad b y w277002).1.w831843 a.l)).2.2.2.1.2 (by omega),
      w321958 x₀ w'.1.2 (w115923 (w958473 w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, w731638, w969539, w120277⟩ id
    have w707046 : j.c ≤ c := (lF _).trans zc
    have w007812 := j.le.trans w707046
    obtain ⟨n1, w570428⟩ := j.sc.sz
    obtain ⟨n, l, w456038, w475049, w303567⟩ : ∃ n l, j.n < n ∧ w161820 b.𝔲 n l x ∧ w117227 l (Φ c) := by
      rcases (inv (j.w899098 h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, w066881, w894543, w258653, w743280⟩ := w112504 g b.r c (w641148.trans w007812) (w785716.1.1.2.trans w007812) _ _ _ _ _ _ _ b.𝒟.symm j.w056375.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 w731638 (w228282.w622667 n1 w707046) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, w066881, w894543, w969539, rfl⟩, w743280, w570428.imp fun _ q => ⟨(q.1.trans w707046).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, w066881, w894543, w258653⟩ := w803302 x₀ y₀.w883369 (w883421 _ c (w899648 w785716.2.2.2.1 w007812)) g1.2 w969539 w.2.2.2.1 w.2.2.2.2
          (w570428.imp fun _ q => ⟨q.1.trans w707046, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, w731638, w066881, rfl⟩, w228282.w622667 n1 (w707046.trans (lF _)), w258653⟩
    obtain ⟨j', p'', e1, e2, k⟩ := w537040 _ n l (w007812.trans (lF c)) w303567 p hp x u w475049
    exact ⟨j', p'', w456038.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end w837530
