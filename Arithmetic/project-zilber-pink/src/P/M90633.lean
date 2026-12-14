import P.M27084
import P.M26824

set_option autoImplicit false
noncomputable section
namespace w837530.v593690
open w581521 w175273 w175273.w892357 w175273.T w175273.J MvPolynomial Filter Topology Metric Matrix
open w810138 (w478944 w750543)
open w810138.F (v343061)
open w228282 (w419489 co v482476 w570889)
open w228282.N (w203803 w011656 w418514 w368519)
open w228282.C (w864450)
open w228282.w334846 (box w348179)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M b c e N : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ}

def w987681 (b : ℕ) (p : B.P r) : Prop := w056784.w334230 p.1 ∧ w399838.w583508 B.D b p.2
def w293545 (l : B.L r) : Set (B.P r) := {z | w668408 l z}
theorem w631966 {l : B.L r} : w293545 l ⊆ B.X r := fun _ h => w175273.L.w579889 h.1.1 h.2.1

theorem w314679 {D : w063846} {U : w508236 D.n} {y v} (o : D.w496948 U y) (h : D.v547096 U N v) :
    LinearMap.range (v.map (Int.cast : ℤ → ℚ)).mulVecLin = U := by
  have m : ∀ a, v.map (Int.cast : ℤ → ℚ) *ᵥ a ∈ U := v286093.w252162 (W := U.comap (v.map (Int.cast : ℤ → ℚ)).mulVecLin)
    fun a => by rw [Submodule.mem_comap, mulVecLin_apply, ← v286093.w680328]; exact (h.2 a).1
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; exact m a) fun a ha => ⟨(N : ℚ)⁻¹ • a, ?_⟩
  have z := v286093.w458269 o (sub_mem (U.smul_mem (N : ℚ) ha) (m a)) fun w hw => by
    have := v286093.w252162 (W := LinearMap.ker ((Matrix.toLinearMap₂' ℚ (w825663 D.L ℚ)).flip w ∘ₗ
      ((N : ℚ) • LinearMap.id - (v.map (Int.cast : ℤ → ℚ)).mulVecLin))) (fun a => by
        have := (h.2 a).2 w hw
        rw [v286093.w680328] at this
        exact (Matrix.toLinearMap₂'_apply' _ _ _).trans this) a
    exact (Matrix.toLinearMap₂'_apply' _ _ _).symm.trans this
  rw [map_smul, mulVecLin_apply, ← sub_eq_zero.1 z, inv_smul_smul₀ (Nat.cast_ne_zero.2 h.1.ne')]

theorem w312980 (x : w037870) (ms : w348179 g r e) {b' : ℕ} (w293067 : ∀ y : B.P r, w987681 b y → w399838.w583508 B.E b' (B.v687841 y)) (w222901 : w399838.w509102 B.E b' c) (N : ℕ) :
    ∃ 𝒩 : Finset (Set (B.P r)), 𝒩.card ≤ (N + 2) ^ ((2 + e) * ((g + r + (g + r)) * (g + r + (g + r)) * ((g + r + (g + r)) * (g + r + (g + r)))) +
      (2 * c + 2) * (B.E.n * B.E.n)) ∧ ∀ l y, w987681 b y → w668408 l y → w117227 l N → w293545 l ∈ 𝒩 := by
  classical
  refine ⟨(box (g + r) ((N + 2) ^ e) ×ˢ Fintype.piFinset fun _ : Fin B.E.n × Fin B.E.n => Finset.Icc (-((c * N ^ 2 : ℕ) : ℤ)) (c * N ^ 2 : ℕ)).image
    fun t => {z | z.1 ∈ w228282.w334846.v202846 t.1 ∧ B.E.w668408 (LinearMap.range ((of fun i j => t.2 (i, j)).map (Int.cast : ℤ → ℚ)).mulVecLin) (B.v687841 z)},
    Finset.card_image_le.trans ?_, fun l y q ad ⟨s, N', s1, s2⟩ => ?_⟩
  · rw [Finset.card_product, pow_add, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul _ (2 * c + 2),
      Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul (w056784.S.w205863 _ _ _) (Nat.pow_le_pow_left ?_ _)
    have := w056784.S.w857491 (2 * c) N 2
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (N.le_add_right 2) 2)
    rw [mul_assoc] at *
    omega
  obtain ⟨h, h1, h2⟩ := ms _ _ N q.1 ad.1 s
  have n := L.w115923 ad.2
  obtain ⟨v, p⟩ := ((x.w924829 _ _ _ n).2.1 N').1 s2
  have dt : w228282.N.w996675 (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = w228282.v015092 l.1 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  refine Finset.mem_image.2 ⟨(fun x => h x.1 x.2.1 x.2.2, fun x => v x.1 x.2), Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun x =>
    Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 x.1 x.2.1 x.2.2)), Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1
      ((w222901 _ _ _ _ (w293067 y q) n p _ _).trans (by exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_left s1 2))))⟩,
    Set.ext fun z => and_congr ?_ (iff_of_eq (congrArg (B.E.w668408 · (B.v687841 z)) (w314679 n p)))⟩
  rw [w228282.w334846.v202846, dt]
  exact ⟨fun u => ⟨u.1, ad.1.2.1, u.2⟩, fun u => ⟨u.1, u.2.2⟩⟩

def v458626 (Θ : B.P r → κ → ℂ) (b K : ℕ) : Prop := ∀ (l : B.L r) V (T : Finset (B.P r)), w299695.w981314 (B.X r) Θ Set.univ b V →
  (∀ p ∈ T, w056784.w334230 p.1 ∧ w399838.w583508 B.D b p.2 ∧ w668408 l p ∧ p ∈ V) → K < T.card →
    ∃ x : ℂ → B.P r, w676963 x ∧ x 0 ∈ T ∧ ∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ w668408 l (x t)
def v795964 (D : w228282.v974137 g r M 𝔲) (θ : w295602 B.D.n ℝ → κ → ℂ) {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ)
    (Z : w228282.w380327 g r M 𝔲) (z : B.P r) : Prop := z.1 ∈ Z.v129527 ∩ Z.Z ∧ w228768 D.θ θ z c₀ ≠ 0 ∧ v343061 (w228768 D.θ θ) c₀ z ∘ j = s

variable (a : w481439) (x₀ : w037870) {c₁ : ℝ} {𝒯} (hg : w228282.w767388 g M c₁ 𝒯) {w942810} (hb : B.D.Base M θ w942810)
include a hb
theorem w361913 (x₀ : w037870) (w166225 : w093973) {K : ℕ} (cn : v458626 (w228768 (co (r := r) M) θ) b K) {W : B.P r → Prop} (h : w859874 (B.X r) (w228768 (co M) θ) b W) (l : B.L r)
    (w130284 : {z ∈ w293545 l | W z}.Countable) (T : Finset (B.P r)) (hT : ∀ p ∈ T, w987681 b p ∧ w668408 l p ∧ W p) : T.card ≤ K := by
  obtain ⟨P, ι, _, U, h1, h2, h3⟩ := h
  refine not_lt.1 fun k => ?_
  have m := fun p o => (h3 p (w631966 (hT p o).2.1)).1 (hT p o).2.2
  obtain ⟨x, x1, w838305, w862646⟩ := cn l _ T h1.v036057 (fun p o => ⟨(hT p o).1.1, (hT p o).1.2, (hT p o).2.1, w631966 (hT p o).2.1, (m p o).1⟩) k
  obtain ⟨y, w223984, -, y2, -⟩ := w877251 x₀ w166225 x1 (P := fun z => z ∈ w293545 l ∧ W z) (by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k => (h2 k).ev
      (fun i => (w228282.N.w356429 a.b x1.1 M i.1).mul (w695105 x1 hb i.2)) (w231901 x1) ((m _ w838305).2 k)] with t t1 t2
    exact ⟨(w862646 t t1).2, (h3 _ (w862646 t t1).1.1).2 ⟨(w862646 t t1).1.2, t2⟩⟩)
  obtain ⟨t, t1, t2⟩ := w223984.2.2.2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact t2 (w133661 x₀ (w231901 w223984 t t1) (w231901 w223984 0 z0) (funext fun i => (w130284.image fun z => v811181 z i).isTotallyDisconnected _
    (Set.image_subset_iff.2 fun t w => ⟨_, y2 t w, rfl⟩) ((convex_ball _ _).isPreconnected.image _ (w631636 w223984 i).continuousOn)
    ⟨t, t1, rfl⟩ ⟨0, z0, rfl⟩))
include hg
theorem w369028 {γ δ} (u : γ ∈ w228282.w457624 g r M) (v : δ ∈ B.D.w499190 M) {z : B.P r} (m : z ∈ B.X r) (m' : v481252 γ δ z ∈ B.X r) :
    w478944 (w228768 (co M) θ z) (w228768 (co M) θ (v481252 γ δ z)) :=
  w390009 ((((a.b.w860498 g r M _ _ hg).mem _).1 u).2 _ m.1) ((hb.sep _ m.2 _ m'.2).2 ⟨δ, v, rfl⟩)
section
variable {D : w228282.v974137 g r M 𝔲} {w : ℕ} (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ) (s : Fin w → ℂ) {Z : w228282.w380327 g r M 𝔲}
  (d1 : ∀ i, (D.α i).degree < b) (d2 : ∀ i, (Z.β' i).degree < b)
include d1 d2
theorem w669010 : w859874 (B.X r) (w228768 (co M) θ) b (v795964 D θ c₀ j s Z) := by
  have n : ∀ z ∈ B.X r, co M z.1 ≠ 0 ∧ θ z.2 ≠ 0 := fun z m => ⟨w228282.C.w875545 (a.b.w860498 g r M _ _ hg) m.1, hb.model.ne _ m.2⟩
  refine ⟨fun z => ∀ o, Sum.elim (fun i z => w228768 D.θ θ z (j i) = s i * w228768 D.θ θ z c₀)
      (fun i (z : B.P r) => w228282.v454453 Z.β (co M z.1) i = w228282.v454453 Z.β' (co M z.1) i) o z, _, inferInstance,
    Sum.elim (fun (_ : Unit) z => w228768 D.θ θ z c₀ = 0) (Sum.elim (fun i z => w228282.v454453 Z.β (co M z.1) i = 0)
      fun i z => w228282.v454453 Z.β' (co M z.1) i = 0), w381933.all ?_, ?_, fun z m => ?_⟩
  · rintro (i | i)
    · refine (v291750 n (isHomogeneous_monomial 1 (D.hom (j i).1 c₀.1).1) ((isHomogeneous_monomial 1 rfl).C_mul (s i)) (d1 c₀.1)
        (j i).2 c₀.2).congr fun z _ => ?_
      rw [map_mul, eval_C, ← w011656, ← w011656, mul_assoc]; rfl
    · refine (w266178 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_monomial 1 rfl) (d2 i)).congr fun z _ => ?_
      rw [← w011656, ← w011656]; rfl
  · rintro (i | i | i)
    · refine (v291750 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d1 c₀.1) c₀.2 c₀.2).congr fun z _ => ?_
      rw [map_zero, zero_mul, ← w011656]; rfl
    · refine (w266178 n (isHomogeneous_monomial 1 (Z.deg i)) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← w011656]; rfl
    · refine (w266178 n (isHomogeneous_monomial 1 rfl) (isHomogeneous_zero _ _ _) (d2 i)).congr fun z _ => ?_
      rw [map_zero, ← w011656]; rfl
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, w560602⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun w560602 i), congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1,
    fun i => (a1.2 i).2⟩, fun ⟨⟨a1, a2⟩, a3, w560602, w531508⟩ => ⟨⟨⟨m.1, fun i => ⟨w560602 i, w531508 i⟩⟩, m.1, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩⟩
theorem w480184 {S : Set (B.P r)} (w686601 : S ⊆ B.X r)
    (hc : (v343061 (w228768 D.θ θ) c₀ '' {τ ∈ S | w228768 D.θ θ τ c₀ ≠ 0 ∧ v343061 (w228768 D.θ θ) c₀ τ ∘ j = s}).Countable) :
    {z ∈ S | v795964 D θ c₀ j s Z z}.Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ B.X r | v795964 D θ c₀ j s Z T ∧ v343061 (w228768 D.θ θ) c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨_, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, w686601 h.1, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ B.X r | v795964 D θ c₀ j s Z T ∧ v343061 (w228768 D.θ θ) c₀ T = x} with e | ⟨T₁, a0, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have := w038129 (B := B) (r := r)
  refine ((Set.countable_univ (α := w810138.w467740 (g + r) × w473129 B.D.n)).image2 ((a.b.w404797 g r M _ _ hg 𝔲 D).2 Z T₁.1 a1.1.1).2.1
    fun γ T => v481252 γ.1 γ.2 (T, T₁.2)).mono fun T ⟨a3, a2, e⟩ => ?_
  obtain ⟨p1, p2⟩ := w175273.M.w643348 (u := D.θ T₁.1) (u' := D.θ T.1) (v := θ T₁.2) (v' := θ T.2) ⟨w228768 D.θ θ T c₀ / w228768 D.θ θ T₁ c₀,
    div_ne_zero a2.2.1 a1.2.1, funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [v343061, Pi.smul_apply, smul_eq_mul, w228768, w504903]; ring)⟩ (Function.ne_iff.2 ⟨c₀, a2.2.1⟩)
  obtain ⟨γ, w747348, T', w583709, w462446⟩ := (D.sep _ a0.1 _ a3.1).1 p1
  obtain ⟨δ, w810668, w623347⟩ := (hb.sep _ a0.2 _ a3.2).1 p2
  obtain rfl : T = v481252 γ δ (T', T₁.2) := Prod.ext w462446 w623347
  exact ⟨(γ, δ), trivial, T', ⟨w583709, (((w669010 a hg hb c₀ j s d1 d2).v477196 (z := (T', T₁.2)) ⟨w583709.1, a0.2⟩ a3
    (w369028 a hg hb w747348 w810668 ⟨w583709.1, a0.2⟩ a3)).2 a2).1.2⟩, rfl⟩
end

variable (w749342 : w432984) (l1 : w436873) (h3 : 3 ∣ M) (red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w987681 b (v481252 γ δ z))
  {G : Finset (w810138.w467740 (g + r) × w473129 B.D.n)} (hG : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, ∃ t ∈ G, w419489 t.1 ∧ t.2 ∈ B.D.w499190 3 ∧
    t.1⁻¹ * γ ∈ w228282.w457624 g r M ∧ t.2⁻¹ * δ ∈ B.D.w499190 M) {𝒩 : Finset (Set (B.P r))} (w610743 : ∀ l y, w987681 b y → w668408 l y → w117227 l N → w293545 l ∈ 𝒩)
include x₀ w749342 l1 red hG w610743
theorem w225675 {S : Set (B.P r)} (h : w632472 M S N) {q : B.P r} (hq : q ∈ S) : ∃ t ∈ G, ∃ l y, w419489 t.1 ∧ t.2 ∈ B.D.w499190 3 ∧ w293545 l ∈ 𝒩 ∧ w987681 b y ∧
    w668408 l y ∧ w478944 (w228768 (co M) θ q) (w228768 (co M) θ (v481252 t.1⁻¹ t.2⁻¹ y)) ∧ S = w892357.w059429 M (v481252 t.1⁻¹ t.2⁻¹ '' w293545 l) := by
  have L := (l1 g r B).2
  have wd : ∀ l x, w668408 l x → v460018 l x = w293545 l := fun l x h => Set.ext ((L l x).1 h).2
  have mm : ∀ {γ δ}, γ ∈ w228282.w457624 g r M → δ ∈ B.D.w499190 M → ∀ p ∈ B.X r, v481252 γ δ p ∈ B.X r := fun u v p h =>
    ⟨w228282.w893910 a.G a.l (w228282.w822929 a.l u) h.1, v568754.w893910 x₀.lv v h.2⟩
  obtain ⟨l, x, a₀, z, rfl⟩ := h
  rw [wd l x a₀] at hq ⊢
  obtain ⟨ε, e1, ε', e2, x, ad, rfl⟩ := hq
  obtain ⟨γ, i, δ, d, w039537⟩ := red x (w631966 ad)
  obtain ⟨_, -, -, -, t⟩ := (w749342 g r B).1 γ i δ d
  obtain ⟨l', -, -, t1, t2⟩ := t l
  obtain ⟨-, w823203, w748634, -⟩ := t2 x ((L l x).1 ad).1
  rw [wd l x ad, wd l' _ (w823203 ad)] at w748634
  obtain ⟨t, u1, w780697, w991243, u4, w801816⟩ := hG γ i δ d
  refine ⟨t, u1, l', v481252 γ δ x, w780697, w991243, w610743 _ _ w039537 (w823203 ad) (t1 N z), w039537, w823203 ad, ?_, ?_⟩
  · rw [← w873907 a i (w228282.w208700 a.l w780697) _ _ (w631966 ad)]
    exact w864450 (w203803 (w369028 a hg hb e1 e2 (w631966 ad) (mm e1 e2 _ (w631966 ad)))) (w369028 a hg hb u4 w801816 (w631966 ad) (mm u4 w801816 _ (w631966 ad)))
  · rw [← w748634, Set.image_image, Set.image_congr fun y (h : y ∈ w293545 l) => (w873907 a i (w228282.w208700 a.l w780697) _ _ (w631966 h)).symm]
    refine Set.Subset.antisymm ((w253176 fun y hy => ?_).trans (w573963 a ?_)) ((w253176 ?_).trans (w573963 a w631966))
    · exact ⟨_, inv_mem u4, _, inv_mem w801816, _, ⟨y, hy, rfl⟩, (w764554 a (w228282.w822929 a.l u4) _ (w631966 hy)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mm u4 w801816 _ (w631966 hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, u4, _, w801816, y, hy, rfl⟩

theorem w342260 : {S : Set (B.P r) | w060384 M 𝔲 S ∧ w632472 M S N}.ncard ≤ G.card * 𝒩.card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => w892357.w059429 M (v481252 x.1.1⁻¹ x.1.2⁻¹ '' x.2))))
  obtain ⟨l, T, ad, -, e⟩ := id h.2
  obtain ⟨t, a1, l, -, -, -, a2, -, -, -, a3⟩ := w225675 a x₀ hg hb w749342 l1 red hG w610743 h.2
    (e.ge (w884074 (((((l1 g r B).2 l T).1 ad).2 T).2 ad)))
  exact Finset.mem_image.2 ⟨(t, w293545 l), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem w283463 (w166225 : w093973) {K w : ℕ} (cn : v458626 (w228768 (co (r := r) M) θ) b K) (D : w228282.v974137 g r M 𝔲) (d1 : ∀ i, (D.α i).degree < b) (d3 : 1 < b)
    {S : Set (B.P r)} (cl : w810138.F.v556251 (B.X r) (w810138.F.w357546 (w228768 D.θ θ)) S) (h : w632472 M S N) (c₀ : Fin D.n × κ) (j : Fin w → Fin D.n × κ)
    (s : Fin w → ℂ) (hc : (v343061 (w228768 D.θ θ) c₀ '' {τ ∈ S | w228768 D.θ θ τ c₀ ≠ 0 ∧ v343061 (w228768 D.θ θ) c₀ τ ∘ j = s}).Countable)
    (Q : Finset (B.P r)) (h1 : ∀ p ∈ Q, p ∈ S ∧ w228768 D.θ θ p c₀ ≠ 0 ∧ v343061 (w228768 D.θ θ) c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, w478944 (w228768 D.θ θ p) (w228768 D.θ θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (w570889 r → w810138.w529675 g M) * (G.card * 𝒩.card)) := by
  classical
  have w841755 := a.b.w860498 g r M _ _ hg
  choose Z w617143 w020316 using w228282.C.w335968 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree < b := fun o i => (w617143 o i).trans_lt d3
  obtain ⟨n, hn⟩ := w228282.C.w995024 D
  have key : ∀ p : Q, ∃ o, ∃ t ∈ G, ∃ l y, w419489 t.1 ∧ t.2 ∈ B.D.w499190 3 ∧ w293545 l ∈ 𝒩 ∧ w987681 b y ∧ w668408 l y ∧
      S = w892357.w059429 M (v481252 t.1⁻¹ t.2⁻¹ '' w293545 l) ∧ v795964 D θ c₀ j s (Z o) (v481252 t.1⁻¹ t.2⁻¹ y) ∧
        w478944 (w228768 D.θ θ p) (w228768 D.θ θ (v481252 t.1⁻¹ t.2⁻¹ y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := w368519 cl a1
    choose o ho using (w841755.off p.1 m.1).2
    obtain ⟨w462446, -, -, _, -, w810668⟩ := (a.b.w404797 g r M _ _ hg 𝔲 D).2 _ p.1 (w020316 o p.1 m.1 ho)
    obtain ⟨-, -, -, w570428⟩ := ((a.l.w556812 g r).2.2 p.1 m.1).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, w087246, w105579⟩ : ∃ q ∈ w228282.v460018 (v482476 g 𝔲) p.1, q ∈ (Z o).Z :=
      ⟨_, w570428.ge ⟨_, (w810668.self_of_nhdsWithin m.1).1, rfl⟩, (w810668.self_of_nhdsWithin m.1).2⟩
    have w817409 : w478944 (w228768 D.θ θ p) (w228768 D.θ θ (q, p.2)) :=
      w390009 ((D.sep _ m.1 q w087246.1).2 (w228282.w884074 _ w087246)) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
    obtain ⟨t, ht, l, y, i, d, w223984, y2, w501625, w822701, w372155⟩ := w225675 a x₀ hg hb w749342 l1 red hG w610743 h (w418514 cl a1 (b := (q, p.2)) ⟨w087246.1, m.2⟩ w817409)
    have m' : v481252 t.1⁻¹ t.2⁻¹ y ∈ B.X r := w368519 cl (w372155.ge (w884074 ⟨y, w501625, rfl⟩))
    obtain ⟨w556408, w620099⟩ := w175273.M.w643348 w822701 (w016688 (w228282.C.w875545 w841755 m'.1) (hb.model.ne _ m'.2))
    refine ⟨o, t, ht, l, y, i, d, w223984, y2, w501625, w372155, ((w669010 a hg hb c₀ j s d1 (d2 o)).v477196 (z := (q, p.2)) ⟨w087246.1, m.2⟩ m' w822701).1
      ⟨⟨w462446 w087246, w105579⟩, ?_⟩, w864450 w817409 (w390009 (w228282.C.w225183 hn w556408) w620099)⟩
    obtain ⟨t, t0, e⟩ := w817409
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, v343061, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o t w456038 l y w475049 w303567 w824431 w353047 w629055 w839076 w670006 w085402 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := w570889 r → w810138.w529675 g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, t p, w293545 (l p))) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨w456038 p, w824431 p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ t p = t p₁ ∧ w293545 (l p) = w293545 (l p₁) := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  have i := w228282.w208700 a.l (w475049 p₁)
  have w130284 := (w480184 a hg hb c₀ j s d1 (d2 (o p₁)) (w368519 cl) hc).image (v481252 (B := B) (t p₁).1⁻¹⁻¹ (t p₁).2⁻¹⁻¹)
  replace w130284 : {z ∈ w293545 (l p₁) | v795964 D θ c₀ j s (Z (o p₁)) (v481252 (t p₁).1⁻¹ (t p₁).2⁻¹ z)}.Countable := by
    refine w130284.mono fun z u => ?_
    exact ⟨_, ⟨(w839076 p₁).ge (w884074 ⟨z, u.1, rfl⟩), u.2⟩, w764554 a i _ (w631966 u.1)⟩
  have := w361913 a hb x₀ w166225 cn ((w669010 a hg hb c₀ j s d1 (d2 (o p₁))).pull (v642264 a x₀ hg.w441847.1 (dvd_trans ⟨2, rfl⟩ hg.w441847.2.1) hb i
    (inv_mem (w303567 p₁)))) (l p₁) w130284 (U.image y)
    (Finset.forall_mem_image.2 fun p hp => ⟨w353047 p, (hU p hp).2.2.le (w629055 p), by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact w670006 p⟩)
  rw [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (w864450 (w085402 p) (by
    rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact w203803 (w085402 p'))))] at this
  omega
end w837530.v593690
