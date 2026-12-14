import P.M24506
import P.M10256
import P.M87970

set_option autoImplicit false
namespace w174642.w812385
open Matrix v805736 v805736.w693728 v805736.w473844 v805736.Top Set
open w810138 hiding v556251 w989219 v043199 dim w316019 w061664 w485932 w912452 w382262 w733592 w232148 w750543
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {ν : w300491 g → ℝ}

theorem v202846 (l1 : v804937) (D : w704127 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ w395336 ≤ 𝔥, a γ '' v232593 𝔨 = v232593 w395336 := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ v232593 𝔥, ∀ Y, w408147 τ Y → w408147 (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (v460876 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (w600514 U).map ψ = w600514 V := fun U V s h => by
    rw [w600514, w600514, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → w600514 (𝔩 : Set (v460876 g ℚ)) ≤ w600514 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let w395336 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : w395336 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 w395336 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have w066881 := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := w600514 𝔥) (q := w600514 𝔥) fun Y h => w066881.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, w512847, e⟩ := w066881.ge Y.2
      exact ⟨⟨Z, w512847⟩, Subtype.ext e⟩
  refine ⟨w395336, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ v232593 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, w694113⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (w694113 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, w512847, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : w600514 (𝔥 : Set (v460876 g ℚ))) = ⟨Z, mono _ le w512847⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', w512847, c'⟩, e⟩

theorem w047801 (D : w704127 𝔥 a j ν) (γ : G) {f : w300491 g → ℂ} (h : f ∈ w414667 𝔥) : (fun τ => f (a γ τ)) ∈ w414667 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := w876214.w345936 ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.w499379 γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have w911673 : 0 ≤ v594492 (a γ τ) := add_nonneg zero_le_one (w876214.w115334 _)
  have h7 : v594492 (a γ τ) ≤ C' * v594492 τ := by rw [v594492, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ w911673 h7 n) (pow_nonneg w911673 n) (abs_nonneg C)

theorem w812365 (l1 : v804937) (w079641 : v972529) (w570428 : F.v461021) (q : F.w537396) : w408297 := by
  intro w398010 w508402 w379032 g 𝔥 G _ a j ν d w807418 τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have w674330 : ∀ γ, ∀ x ∈ v232593 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have w399631 : ∀ γ, ∀ x ∈ v232593 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, w240283⟩ := w508402 g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, w831843, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ w070671 𝔥, ∀ x ∈ v232593 𝔥, a γ x = v089970 δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have w136914 : ∀ γ (δ : w467740 g), (∀ x ∈ v232593 𝔥, a γ x = v089970 δ.1 x) → ∀ x ∈ v232593 𝔥, a γ⁻¹ x = v089970 (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← w303234 w079641 δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), w399631 γ x hx]
  have w222759 : ∀ γ γ' (δ δ' : w467740 g), (∀ x ∈ v232593 𝔥, a γ x = v089970 δ.1 x) → (∀ x ∈ v232593 𝔥, a γ' x = v089970 δ'.1 x) →
      ∀ x ∈ v232593 𝔥, a (γ * γ') x = v089970 (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, w108821 w079641 _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (w070671 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ v232593 𝔥, a γ x = v089970 δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (w115685 w079641 x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', w222759 _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, w136914 _ _ v⟩ }
  have w777816 : Γ.FiniteIndex := by
    obtain ⟨Λ, w746135, h⟩ := w807418
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, w222759 _ _ _ _ (w136914 _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite w746135.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ v232593 𝔥, v609327 (fun δ : w070671 𝔥 => v089970 δ.1.1) Γ E = v609327 a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have w833695 : ∀ E ⊆ v232593 𝔥, v609327 a ⊤ (v609327 a G₁ E) = v609327 a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have w391106 : ∀ γ, ∀ E ⊆ v232593 𝔥, a γ '' v609327 a G₁ E = v609327 a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, w831843.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, w831843.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, v556251 (v232593 𝔥) (w382262 𝔥 (fun δ : w070671 𝔥 => v089970 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      v556251 (v232593 𝔥) (w414667 𝔥) W ∧ v609327 a G₁ W = W := fun W =>
    (w240283 Γ W).trans (and_congr_right fun h => by rw [st W (w278335.1 h).1])
  obtain ⟨p1, p⟩ := w379032 g 𝔥 _ _ _ 1 d0 Γ w777816
  obtain ⟨⟨p2, -, w182631, w042049, w829526⟩, w682313, -⟩ := p τ hτ
  obtain ⟨w087246, w105579, w358612, w862949, w343697⟩ := q _ G a ⊤ (v232593 𝔥) _ (w746268 𝔥 a j ν ⊤) _ (w733592 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := w278335.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨w278335.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← w391106 γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, w780697, w991243⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, w399631 γ x u⟩
      refine ⟨_, w047801 d γ⁻¹ u1, w780697, ?_⟩
      rintro _ ⟨y, w223984, rfl⟩
      exact (congrArg f (w674330 γ y (h1 w223984))).trans (w991243 y w223984))
    (fun W => (w398010 g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((w278335.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, w456038, w475049, rfl⟩ γ -
      obtain ⟨w395336, w747348, w583709⟩ := v202846 l1 d γ 𝔨 w456038
      exact ⟨w395336, w747348, w583709 ▸ w475049.image _, by rw [st _ (w339806 w456038), st _ (w339806 w747348), w391106 γ _ (w339806 w456038), w583709]⟩)
    (fun S' => ⟨fun ⟨𝔨, w456038, w475049, e⟩ => ⟨_, ⟨𝔨, w456038, w475049, rfl⟩, by
      rw [st _ (w339806 w456038)]; exact e.trans (w833695 _ (w339806 w456038)).symm⟩, by
      rintro ⟨_, ⟨𝔨, w456038, w475049, rfl⟩, rfl⟩
      exact ⟨𝔨, w456038, w475049, by rw [st _ (w339806 w456038)]; exact w833695 _ (w339806 w456038)⟩⟩) ⟨w182631, w829526⟩
  have hu : ∀ W, v954721 (fun p q => ∃ γ, q = a γ p) W = v609327 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((w398010 g 𝔥 G a j ν d ⊤ W).1 h).2, w862949.1, ?_, w862949.2⟩, w343697 w682313,
    w570428 _ _ _ _ w087246 w862949 (w343697 w682313)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show v954721 (fun p q => ∃ γ ∈ Γ, q = v089970 γ.1.1 p) {x} = v609327 (fun δ : w070671 𝔥 => v089970 δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← w833695 _ s]
    exact w105579 _ b
  · rw [show v043199 _ _ _ = _ from w358612]
    exact w042049

end w174642.w812385
