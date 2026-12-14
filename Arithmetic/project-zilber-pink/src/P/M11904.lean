import P.M05219
import P.M18517
import P.M95768

set_option autoImplicit false
noncomputable section
namespace w175273.v528738
open Matrix Module w581521 w581521.L w581521.w063846 w581521.w234091
open w228282.w642562 (w022064)

variable {D : w063846} {x y x' y' : w295602 D.n ℝ} {U b : w508236 D.n}

theorem v648083 (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.w481399 b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [w512220, add_mulVec, mulVec_add, mulVec_add, w860166.1 (c hz') a ha, w605519 z a', w860166.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem w153599 (w924829 : F.w311857) {t : w295602 D.n ℤ} (nb : D.w496948 b x) (p : w290982 D b t x) (hU : U ≤ D.v804134 x) : D.w107538 U ≤ D.w481399 b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, w597550, am, -⟩ := w924829 D b x nb
  have nm := (w924829 D _ x (w115923 am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ w729349 (w684624 t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ w729349 (w684624 t) = 0 := p.2 _ p.1 (w567354 _)
    have h2 := w796401.1 hz _ (w663332 p.1)
    rwa [w605519, w550753, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.v804134 x ≤ (b ⊓ D.w481399 (D.v804134 x)) ⊔ D.w481399 b := sInf_le ⟨v648083 (w733777 nb nm).2.1 w597550.2.1 fun z hz =>
      w860166.2 fun a ha => w860166.1 hz a ha.1, by
    rw [w384980]
    refine Submodule.mem_sup.2 ⟨a, w990276.2 fun φ => ⟨w990276.1 ha φ, (w566471.w154488 nb.1).2 (p.2 _ (w990276.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← w194913, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, w860166.1 ha'.2 m (hU hm), zero_add, ← e, w512220, add_mulVec, w860166.1 hz' a ha.1, zero_add]
  exact w597550.2.1 z hz z' hz'

theorem v791119 (w924829 : F.w311857) (w485162 : F.w814132) (w883369 : w792789) {t : w295602 D.n ℤ} {N N' : ℕ} (tb : D.v970510 b y) (lb : b ≤ D.v804134 y)
    (w : x ∈ D.v460018 b y) (p : w290982 D b t x) (w410407 : D.v970510 U x) (w013148 : U ≤ D.v804134 x) (ne : U ≠ ⊥) (w271599 : D.v699124 b N) (w116464 : D.v699124 U N') :
    D.v970510 (b ⊔ U) y ∧ b ⊔ U ≤ D.v804134 y ∧ b < b ⊔ U ∧ D.v699124 (b ⊔ U) (N * N') := by
  obtain ⟨w370229, w779527, -⟩ := (w485162 D b y).2 tb
  replace w370229 := w370229 x w
  have c : U ≤ D.w481399 b := ((w485162 D U x).2 w410407).2.1.ge.trans (w153599 w924829 w370229.1 p w013148)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ w825663 D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((w883369 D).2 x w.1).2.2 b w779527 _ (w663332 ha) _ (w663332 (c hz))
    rw [v027078, v286093.w330584] at this
    exact_mod_cast this
  have w684822 : D.v970510 (b ⊔ U) x := ⟨⟨w.1, v648083 w370229.1.2.1 w410407.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [w969224, mulVec_add, w384980]
      exact Submodule.add_mem_sup (w370229.1.2.2 a ha) (w410407.1.2.2 z hz)⟩, fun V s h => sup_le
    (w370229.2 V s ((inf_le_inf_right _ (w156905.2 le_sup_left)).trans h))
    (w410407.2 V s ((inf_le_inf_right _ (w156905.2 le_sup_right)).trans h))⟩
  refine ⟨((w485162 D _ x).2 w684822).1 y ⟨tb.1.1, w156905.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (w013148.trans (sInf_le ⟨(w958473 tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos w271599.1 w116464.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (w156905.2 lb w.2) (w958473 tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => v286093.w458269 w410407.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, w802905⟩ := w271599.2 a
    obtain ⟨p2, w066881, w538570⟩ := w116464.2 a
    have e : w684624 ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • w684624 p1 + (N : ℚ) • w684624 p2 := by ext i; simp [w684624]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ w066881), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := w802905 r hr
    have a2 := w538570 z hz
    have a3 := o _ m1 z hz
    have w560602 := (w198395 _ _).trans (o r hr _ w066881)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * w560602

theorem w524655 (re : w883958) (w222901 : w112019) (m0 : v132643) (pt : w453409) (t1 : v999912) (t2 : w074002) (w823203 : w561525) (C : D.v410370) :
    ∃ (κ : ℕ) (R : Set (w295602 D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, v089970 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.v970510 U y → D.v699124 U X →
      ∃ x ∈ D.v460018 U y, ∃ t, w290982 D U t x ∧ ∃ Q : Finset (w295602 D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.w180751 σ y y u → ∃ x' ∈ Q, ∃ v, C.w180751 σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E w222901 using fun P => w222901 D P c c0
  choose κ w823203 using fun P P' => w823203 D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := w566471.w837111 D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.v035323 P c y}, re, fun y ⟨P, hP, hr⟩ U X w109547 de => ?_⟩
  obtain ⟨v, w573381, w165243⟩ := w222901 P U y X hr w109547.1 de
  obtain ⟨y₁, w, w524655⟩ := t1 D t U y X v pt w109547.1 ⟨de.1, w165243⟩
  choose Q w430135 hQ using fun P' => w823203 P P' y U X (B * (A * X ^ 2) ^ 2) hr w109547 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (w573381 p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, w524655, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (w430135 P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (w566471.v728609 le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, w560602⟩ := t2 D _ σ y u U _ y₁ mk w109547 w w524655
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (w560602 ▸ tr) r'⟩, _, ((m0 D (w964141 C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem w467416 (lv : F.w249175) (w599009 : F.w997614) {γ : w473129 D.n} (hγ : γ ∈ D.w499190 3) {X : ℝ} : w219439 D X y y' → w219439 D X (v089970 γ y) y' := by
  rintro ⟨U, N, w109547, le, de, hN, δ, hδ, w, hw, rfl⟩
  have w109143 := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := w599009 D D _ U y ((lv D 3).2 γ w109143) w109547.1
  rw [v286093.w555126] at im cm t
  exact ⟨_, N, t w109547, (Submodule.map_mono le).trans cm.ge, v286093.w497516 w109143 de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← v286093.w963817, inv_mul_cancel_right]⟩

variable {C : D.v410370} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
theorem w097138 (h : σ (C.ζ 3) = C.ζ 3) (m : C.w180751 σ x x' u) : w022064 (C.θ 3 x') = fun i => σ (w022064 (C.θ 3 x) i) :=
  funext fun _ => (w566471.w772619 ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem w041353 (hx : x ∈ D.X) (hy : y ∈ D.X) : w022064 (C.θ 3 y) = w022064 (C.θ 3 x) ↔ y ∈ w059429 (D.w499190 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => w566471.w772619 ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have w271445 : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero w271445 hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ w271445]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem w538610 (m0 : v132643) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : w022064 (C.θ 3 y) = fun i => σ (w022064 (C.θ 3 x) i)) :
    ∃ u, C.w180751 σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (w041353 (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (w097138 h m).symm)
  exact ⟨_, ((m0 D (w964141 C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem v959090 (w391106 : w573373) (m0 : v132643) (hK : K) (w482155 : w706953) {S : w911996} (w370229 : D.v970510 b x) (hy : y ∈ D.v460018 b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).w180751 σ x x u) (hy' : y' ∈ D.X)
    (e : w022064 ((S.C D).θ 3 y') = fun i => σ (w022064 ((S.C D).θ 3 y) i)) : y' ∈ w059429 (D.w499190 3) (D.v460018 b x) := by
  obtain ⟨V, -, w032096, fr, -, H⟩ := (w391106 S D σ x x u m).2.2 b w370229
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (w482155 D _ σ x u b m w370229)).2.1 b V w032096).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, w646542, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (w041353 hz.1 hy').1 (e.trans (w097138 h w646542).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, w156905.2 le hz.2⟩, rfl⟩
end w175273.v528738
