import P.M76546
import P.M66877
import P.M01167

set_option autoImplicit false
noncomputable section
namespace w399838.w881619.w287858
open w581521 U.v129527 B.w529675 Pointwise

theorem w754151 : w397094 := fun n L J _ J' m M R r θ ζ a => by
  have h := w126603 L m
  have h2 := w082110 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', w333690 L (v202846 L J') (w293545 L J') (w499190 L J') θ' M R ζ ∧
      w500268 L (v202846 L J') (w293545 L J') θ' = w500268 L (v202846 L J) (w293545 L J) θ := by
    rw [h, h2, w085445 h]
    exact ⟨θ, (w482485 L).1 a, rfl⟩
  replace q : v439092 L J' θ' = v439092 L J θ := q
  refine ⟨θ', (w482485 L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨w223361, p', q'⟩ : ∃ w223361 : Fin r' → (Fin n → Fin (w293545 L J') → ℂ) → ℂ,
        (∀ i, w421224 L (v202846 L J') (w293545 L J') (Γ ⊓ w499190 L J' M) w (w223361 i)) ∧
          w500268 L (v202846 L J') (w293545 L J') w223361 = w500268 L (v202846 L J) (w293545 L J) Θ := by
      rw [h, h2, w085445 h]
      exact ⟨Θ, fun i => (w727371 L).1 (o i), rfl⟩
    replace q' : v439092 L J' w223361 = v439092 L J Θ := q'
    have := b Γ (by unfold v185394; rwa [w975816 h]) V (by rwa [w773417 h h2]) r' w223361 δ D e K e0 f z
      ⟨⟨w, l, fun i => (w727371 L).2 (p' i)⟩, by rwa [q', h, w085445 h], by rwa [q, q', h]⟩ (by unfold w651722; rwa [q', h])
    unfold w133511 w651722 at this ⊢
    rwa [q, h, w450013 h h2, w475269 h h2, w676123 h, w869173 h] at this
  · unfold w073293 w838303 v724242 at e ⊢
    rwa [q, h, w085445 h, w975816 h, w450013 h h2, w475269 h h2, w676123 h, w869173 h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : w297251 Γ T j C C' S S' K K') (q : w297251 Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.w529675.w508236 C' Y) (z : S' Z) (h : Y ⊆ w557745 Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ v157470 C' Z' = v157470 C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.v387518 y
  obtain ⟨t, m, e⟩ := q.w996693 y' (q.w537118 s).1 ((w919389.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.w537118 s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, w689640 e, by
    rw [p.w580768 (q.w537118 s').1, p.w580768 (q.w537118 s).1, ← q.w580768 (q.w537118 s').1, ← q.w580768 (q.w537118 s).1, w207126 (q.t t m)]⟩

theorem v387518 (lv : w581521.F.w249175) (w357546 : v568754.w846000) (w131407 : B.w645653) (w962180 : B.w564513) (n1 : w810138.F.w966260) : w720146 := fun D M Γ _ ar S V W o l => by
  let := w845128 D.n
  obtain ⟨n, -⟩ := w131407 D Γ ar
  obtain ⟨-, -, -, w570428, w074350⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.w499190 1 := fun γ g => v568754.w648609 lv (ar.1 γ g)
  have w823203 : ∀ γ, w323984 D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, w894543, -, w743280⟩ := v537254 (H := D.w499190 1) (fun γ g => w823203 γ (v568754.v905798 lv g)) fun γ g => w823203 γ (v568754.v905798 lv g)
  have i : v185394 D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => w743280 γ (v568754.w648609 lv g)⟩
  obtain ⟨P, -, p⟩ := w020806 lv w357546 w131407 w962180 i ⟨ar.1, _, le_rfl, w823203⟩ m1 w894543
  obtain ⟨Q, -, q⟩ := w020806 lv w357546 w131407 w962180 i (Γ := D.w499190 1) ⟨fun γ g => v568754.v905798 lv g, U, le_rfl, fun γ g =>
    (w743280 γ (v568754.w648609 lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) w894543
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans w919389)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, w617143, w020316, w209388⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, v568754.w648609 lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : w989219 D.L D.y₀ Γ = w810138.F.w989219 D.X (v568754.w296653 D Γ) := by
    unfold w989219; rw [show v556251 D.L D.y₀ Γ = _ from funext fun W => propext (w357546 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = w810138.F.dim D.X (v568754.w296653 D Γ) := by unfold dim v043199; rw [e]; rfl
  have p := (w074350 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, w733592 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, w617143, w020316, congrArg sSup w209388⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, w733592 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := w570428 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold w316019 at *
  omega
end w399838.w881619.w287858
