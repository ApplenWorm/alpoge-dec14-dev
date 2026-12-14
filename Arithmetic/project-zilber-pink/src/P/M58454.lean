import P.M36181
import P.M15673
import P.M63646
import P.M17705
import P.M18682
import P.M90223
import P.M25418

set_option autoImplicit false
noncomputable section
namespace w837530.H.w461448
open Matrix w581521 w399838.K w399838.K.P
open w399838 (w524132 A w265480 w733626 w671894 w224615 w451509 w547025 w864701 v405338)
open w810138 (w478944 w814753)
open w810138.F (w357546 dim)

theorem v122109 {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : w810138.F.w260135) (w303567 : w810138.F.w513889)
    (m : w810138.F.v827334 X θ 𝒯) (w : w810138.F.w989219 X (w357546 θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ w810138.F.v556251 X (w357546 θ) (C i) ∧ dim X (w357546 θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (w357546 θ) (C i) ≤ d := by
  choose! s hs using fun i (c : w810138.F.v556251 X (w357546 θ) (C i)) => ((w303567 _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem w779923 {F S} (N : w451509 F S) {D E : w063846} {M R : ℕ} (d : w224615 D R) (d' : w224615 E R) (l : w399838.v080436 M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : w295602 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : w671894 (F R) (w547025 E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, w343542 α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, w343542, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.w779923 E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [w399838.w060607.w511838 (c := 1) (Int.ofNat_le.2 p) p, w399838.w060607.w031921 p]) (fun _ => w399838.w060607.w031921 p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : w399838.K.Sc} {β : Type} [v405338 ℂ β] {C : β → Prop} (h : w671894 (s.v836415 4) C) (c : w399838.v811181 ℂ β ≤ s.v836415 9) (α : Type) [v405338 ℂ α] (f : α → β)
    (j : ℕ) [w299855 ℂ s f j] : w673381 w864701 s (fun _ a => C (f a)) (max 9 j + 1) := w673381.comp (S := fun _ => C) ⟨c, w377051 h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem v439092 {s : w399838.K.Sc} [w439279 w864701 s] {κ w568087 μ ν ν' : Type} [Fintype κ] [Fintype w568087] [Fintype μ] [Fintype ν] [Fintype ν']
    [w219439 s (Fintype.card κ) 4] [w219439 s (Fintype.card w568087) 4] [w219439 s (Fintype.card μ) 4] [w219439 s (Fintype.card ν) 4] [w219439 s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (w568087 → ℂ) × (ν' → ℂ) → Prop} (ι : w568087 → κ) (c : w671894 (s.v836415 4) C) (q : w671894 (s.v836415 4) Q) (g₁ : w671894 (s.v836415 4) G₁) (g₂ : w671894 (s.v836415 4) G₂)
    (g : w671894 (s.v836415 4) G) : w671894 (s.v836415 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (o097893 s _ _)
  have q := lift q (o097893 s _ _)
  have g₁ := lift g₁ (o097893 s _ _)
  have g₂ := lift g₂ (o097893 s _ _)
  have g := lift g (o097893 s _ _)
  exact w946645 s 40

open w175273 w175273.w892357 w581521.w234091.v747052
theorem w139603 (a : w481439) (xs : w037870) (lp : w234091.w689893) : w785499 := by
  rintro cmp con w921768 w530418 w709586 F S w586492 N w854348 w377640 tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨w785716, -⟩, w537118⟩ l x ad sz
  dsimp only at w785716 w537118 l x ad sz ⊢
  have w894543 : 3 ∣ M := lv.v177035 three_pos (le_trans (by omega) (w299695.w633640 8 _))
  have w566685 : M ≤ R := (w299695.w633640 95 M).trans w785716.1
  have w011638 : g ≤ R := le_self_add.trans w785716.2
  have w325772 : w399838.v080436 M R := ⟨lv.1, w894543, w566685⟩
  have w277002 := ((S.C B.D).base M lv.1 w894543).1
  have w462446 := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := w921768 g M (lv.mono (by omega) le_rfl) r B _ _ _ w277002
  obtain ⟨U, w714672, w708880, w807418, H⟩ := tgt g r B R l x w537118 w785716.2 ad sz
  obtain ⟨G, w327731, hG⟩ := w377640 g B.w878712 B.ρ B.π B.w979631 M R lv w785716.1 w011638 w537118.2.1 w537118.2.2.2
  obtain ⟨𝒯, w097175⟩ := lm.mod
  have n1 := a.G.f.w398042 _ _ _ (a.G.f.w602140 _ _ _ _ _ w097175).1
  have w962180 : ∀ {k}, w668408 k x → w496948 k x := fun h => ⟨(((a.l.w556812 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, w581521.L.w115923 h.2⟩
  have w333408 : w234091.w056596 B.E 3 (w581521.w059429 (B.E.w499190 3) (B.E.v460018 U (B.v687841 x))) := (xs.w095070 _ _ _ _ _ three_pos dvd_rfl w462446 _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl w462446 U _ (w581521.L.w115923 w714672.2)).1.1
  have w686601 : ∀ {P : Type} {X W : Set P} {𝓕}, w810138.F.v556251 X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ w228282.w982834 g r, B.π (w228282.v918804 T) ∈ B.w878712.X := fun T h => B.w979631.2.2.2.2.1.1 h.2
  have w539497 : ∀ z ∈ B.X r, B.v687841 z ∈ B.E.X := fun z h => (B.w938532.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have w943191 : v460018 l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.w938532.2.1 _ _).1 h.2.1).2⟩
  have w674330 : ∀ z ∈ B.X r, z ∈ w892357.w059429 M (v460018 (l.1, ⊤) x) ↔ z.1 ∈ w810138.w059429 (w228282.w457624 g r M) (w228282.v460018 l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, w539497 (T, z.2) ⟨v.1, h.2⟩, w581521.L.w889875⟩, Prod.ext e (w765056 _).symm⟩⟩
  have w234395 := n1.1 _ _ (lm.alg (l.1, ⊤) x (w962180 ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, w581521.L.w889875⟩)).1.1
    ((((w709586 g M lv r 𝔲 𝒟 w894543 B _ _ _ w277002).2.1 ⊤).1 _).1 (w530418 g M lv r 𝔲 𝒟 w894543 B _ _ _ w277002 _ w333408)).1
  have w627666 := lm.alg l x (w962180 ad)
  have cn : ∀ T ∈ w228282.w982834 g r, ∀ t : ℂ, t ≠ 0 → w478944 (w814753 M (w228282.v918804 T)) ((t • w228282.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := w601798 w586492 w537118.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.v836415 4 := s.up (i := 1)
  have := v783589.w303121.w601798 w586492 w537118.1.1
  have : w399838.K.w219439 s g 0 := ⟨w011638⟩
  have : w399838.K.w219439 s r 0 := ⟨le_add_self.trans w785716.2⟩
  have : w399838.K.w219439 s M 0 := ⟨w566685⟩
  have w456038 : w399838.K.w219439 s (Fintype.card (w228282.w247873 g r M)) 4 := ⟨o097893 s _ _⟩
  have w475049 : w399838.K.w219439 s (Fintype.card (w810138.w529675 g M)) 4 := ⟨o097893 s _ _⟩
  have w303567 := fun D M' (d : w224615 D R) (v : w399838.v080436 M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : w399838.K.w219439 s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := w303567 _ _ w537118.1 w325772
  have := w303567 _ _ w537118.2.1 w325772
  have := w303567 _ 3 w537118.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) w537118.1.1⟩
  have g1 := w779923 N w537118.2.1 w537118.2.2.1 w325772 (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := w738141 B.e x
    obtain ⟨y, y', rfl⟩ := w738141 B.e y
    simp only [B.w938532.1, w560952, w556606]) fun z m => by
      obtain ⟨x, x', rfl⟩ := w738141 B.e z
      simpa only [w556606] using ((B.w938532.2.1 _ _).1 m).1
  have g2 := w779923 N w537118.1 w537118.2.2.1 w325772 (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := w738141 B.e x
    obtain ⟨y, y', rfl⟩ := w738141 B.e y
    simp only [B.w938532.1, w560952, w682564]) fun z m => by
      obtain ⟨x, x', rfl⟩ := w738141 B.e z
      simpa only [w682564] using ((B.w938532.2.1 _ _).1 m).2
  have w492105 := v439092 (s := s) (fun c => (none, c)) (w377051 (con g M lv r R w785716 _ _ ad.1 sz.1) (w349825 w586492 (n := 4) (by omega) R))
    (w377051 (w854348 B.E (F R) ⟨s.w774495 1, ⟨w537118.2.2.1.2.1.1.trans u0, fun i j k => (w537118.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => w399838.w060607.w758391 (w537118.2.2.1.2.2 j) u0⟩ U _ w714672.2 w807418) (s.up (i := 2))) (w377051 g1 u1) (w377051 g2 u1) (w377051 w327731 u1)
  refine w377051 (cmp _ _ _ _ 𝒯 (s.v836415 40) _ _ w097175 (s.w774495 40) (o097893 s _ _) w234395 ⟨⟨w627666.1, fun z h => ?_⟩, fun W ⟨w, w448475⟩ w174216 => ?_⟩
    ((congrArg (w671894 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr w492105)) ((w586492.le _).trans ((s.v639272 40).ge.trans (s.up (j := 99))))
  · have w922789 := w686601 w627666.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact w228282.N.w418514 w234395 ⟨w884074 ⟨m.1, m.2.1, w581521.L.w889875⟩, w943191 m, 1, one_mem _, _, (w708880.ge m).2, (w765056 _).symm⟩ w922789
      ((lm.sep w (w943191 m) z w922789).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (w810138.v460876 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (w810138.w467740 (g + r)) := Subtype.countable
    have : Countable (w427199 B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (w473129 B.E.n) := Units.val_injective.countable
    obtain ⟨i, w127315, le⟩ := v122109 a.G.f.w508321 a.G.f.w177008 w097175 w (fun i : w810138.w467740 (g + r) × w473129 B.E.n => w892357.w059429 M {w ∈ B.X r |
        w.1 ∈ w810138.v089970 i.1.1 '' w228282.v460018 l.1 x.1 ∧ B.v687841 w ∈ v089970 i.2 '' B.E.v460018 U (B.v687841 x)}) (d := w457948 l x) fun p h => by
      obtain ⟨w223984, w043532, η, hη, y, hy, e⟩ := w448475 h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (w674330 p w043532).1 w223984
      obtain ⟨k, w183657, le, w788783⟩ := H γ (w228282.w822929 a.l hγ) η hη p w043532 ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p w183657
      rw [w788783] at this
      exact ⟨(γ, η), w884074 ⟨w043532, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ w627666.1).2 W w ⟨w174216, nn⟩).not_ge ((n1.2.2.2.1 _ _ w127315).trans (le.trans w627666.2.ge))
  · rintro ⟨p, ⟨w223984, w043532, w354098⟩, t, t0, rfl⟩
    exact ⟨t • w228282.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.v687841 p), (S.C B.w878712).θ M (B.π (w228282.v918804 p.1)),
      ⟨p.1, (w674330 p w043532).1 w223984, t, t0, rfl⟩, ⟨_, w354098, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.v687841 p, w539497 p w043532, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, v687841, w556606]⟩,
      ⟨B.v687841 p, w539497 p w043532, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, v687841, w682564]⟩,
      (hG _ w043532.1.2 _ (πX _ w043532.1) _ _ (cn _ w043532.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (w765056 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, w354098, t', t1, p0⟩, ⟨w223984, m1, s1, s1', n1, w353704, e1⟩, ⟨y2, w066881, s2, s2', w570428, w780395, e2⟩, hg, hz⟩
  have w941262 : T ∈ w228282.w982834 g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ w228282.w893910 a.G a.l (w228282.w822929 a.l u) v.1
  obtain ⟨y, y', rfl⟩ := w738141 B.e y
  obtain ⟨l1, w079641, -⟩ := lp _ _ _ _ B.w938532
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.w878712.w499190 3, ∃ β ∈ B.D.w499190 3, z = w234091.v780494 B.e (v089970 α y) (v089970 β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (w462446.sep _ (w686601 w333408.1 w354098) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, w780697, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, w780697, w196064 e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k w223984 m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 w066881 s2 w570428 (congrArg Prod.fst e2 :)
  simp only [w556606, w682564, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, w694113⟩ := (hG _ w941262.2 _ ((B.w938532.2.1 _ _).1 m1).1 _ _ (cn T w941262 t t0) ⟨s1', w353704, e1.2⟩).1 hg
  obtain ⟨η, w033666⟩ := w079641 (c⁻¹ * α) β
  have w043532 : (T, v089970 β y') ∈ B.X r := ⟨w941262, ((B.w938532.2.1 _ _).1 w066881).2⟩
  refine ⟨_, ⟨(w674330 _ w043532).2 hT, w043532, w333408.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (w912113 xs.lv _ w894543 a3)) a1, β, a2, w033666⟩, _, w354098, ?_⟩⟩,
    t * s2', mul_ne_zero t0 w780395, funext fun i => ?_⟩
  · rw [w196064 w033666, w088002, w694113, ← w088002, inv_mul_cancel, w765056]; rfl
  · simp only [hz, e2.2, w228768, Pi.smul_apply, smul_eq_mul]; ring

end w837530.H.w461448
