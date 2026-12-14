import P.M15673

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w892357 w810138.F w014075
open w228282 (w143928.mono w143928.v873474)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (w810138.w467740 G) := have : Countable (w810138.v460876 G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (w473129 n) := have : Countable (w427199 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem v117186 (a₀ : w481439) (lv : F.w249175) (w749342 : w432984) (l1 : w436873) {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (w419095 : w228282.w642562.w886607 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, w496948 l x → w228282.v482476 g 𝔲 ≤ l.1 → v556251 (B.X r) 𝓕 (w059429 M (v460018 l x))) (em : v556251 (B.X r) 𝓕 ∅)
    (w511153 : ∀ W (𝒞 : Set (Set (B.P r))), w989219 (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, v556251 (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : w496948 l x) (w570428 : w228282.v482476 g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : w989219 (B.X r) 𝓕 W)
    (w518100 : p ∈ W) (w247127 : W ⊆ w059429 M (v460018 l x)) (w187560 : W ⊆ v657442 M 𝔲 p) : ∃ b ∈ v460018 l x, b ∈ w059429 M {p} ∧ w457948 (w240665 𝔲 b) b = w457948 (w240665 𝔲 p) p ∧
      w496948 (l ⊓ w240665 𝔲 b) b ∧ W ⊆ w059429 M (v460018 (l ⊓ w240665 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 w419095 x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => w031880 (γ := γ) (δ := δ) w749342 l1 w419095 (w228282.w822929 (M := M) a₀.l u) (w912113 lv _ h3 v) hp
  have w189907 : ∀ γ ∈ w228282.w457624 g r M, ∀ δ ∈ B.D.w499190 M, ∀ b ∈ v460018 l x ∩ v481252 γ δ '' v460018 (w240665 𝔲 p) p,
      w496948 l b ∧ w668408 (w240665 𝔲 (v481252 γ δ p)) b ∧ v460018 l x ∩ v481252 γ δ '' v460018 (w240665 𝔲 p) p = v460018 l b ∩ v460018 (w240665 𝔲 (v481252 γ δ p)) b ∧
        w457948 (w240665 𝔲 (v481252 γ δ p)) b = w457948 (w240665 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, w823203⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨w456038, w475049⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨w747348, w583709, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, w915672, -⟩ := ((L _ _).2 w456038).2.2.1 b hb.2
    exact ⟨w747348, (w475049 b).1 hb.2, by rw [w583709, c2], w915672.trans w823203⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, w512847⟩ := w511153 _
    ((fun q : w810138.w467740 (g + r) × w473129 B.D.n => w059429 M (v460018 l x ∩ v481252 q.1 q.2 '' v460018 (w240665 𝔲 p) p)) ''
      {q | q.1 ∈ w228282.w457624 g r M ∧ q.2 ∈ B.D.w499190 M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (v460018 l x ∩ v481252 γ δ '' v460018 (w240665 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : w059429 M (v460018 l x ∩ v481252 γ δ '' v460018 (w240665 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show v556251 _ _ (w059429 M (v460018 l x ∩ v481252 γ δ '' v460018 (w240665 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨w747348, w583709, w462446, -⟩ := w189907 γ u δ v b hb
        obtain ⟨w810668, w623347, -⟩ := ((L l b).2 w747348).2.2.2 _ ((L _ b).1 w583709).1
        have := al _ b w810668 (le_inf w570428 le_sup_right)
        rwa [w623347, ← w462446] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := w247127 hw
      obtain ⟨γ₂, w560602, δ₂, w531508, b₂, w142267, e2⟩ := w187560 hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) w560602, mul_mem (inv_mem a2) w531508⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, w142267, ?_⟩, e1⟩
      have w674330 := w228282.w822929 a₀.l a1
      rw [w873907 a₀ (w228282.w822929 a₀.l w560602) (w228282.w208700 a₀.l w674330) _ _ (((L _ p).2 (nm p hp)).2.1 w142267),
        show v481252 γ₂ δ₂ b₂ = v481252 γ₁ δ₁ b₁ from e2.symm.trans e1, w764554 a₀ w674330 _ (lx.2.1 a3)])
  obtain ⟨b, hb, w557745, -⟩ := w568053 a₀ (fun _ z => lx.2.1 z.1) (w512847 w518100)
  obtain ⟨γ', u', δ', v', p₀, f670928, w779527⟩ := id w557745
  rw [show p₀ = p from f670928] at w779527
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w189907 γ u δ v b hb
  have w034423 := lx.2.1 hb.1
  have w623347 : w457948 (w240665 𝔲 b) b = w457948 (w240665 𝔲 p) p := by rw [w779527]; exact (mm γ' u' δ' v').2.2
  have w355749 := (((L _ b).2 ((L _ b).1 w583709).1).2.2.2 _ (nm b w034423)).2.2.2.2 (by rw [inf_eq_right.2 (w625678 a₀ w583709 le_sup_right)]; omega)
  obtain ⟨w331617, w709898, -⟩ := ((L l b).2 w747348).2.2.2 _ (nm b w034423)
  exact ⟨b, hb.1, w557745, w623347, w331617, w512847.trans (w253176 (by rw [w709898]; exact w462446.le.trans (Set.inter_subset_inter_right _ w355749)))⟩

theorem w123244 (a₀ : w481439) (lv : F.w249175) : w494019 := by
  intro w749342 l1 w544947 al w579066 ge sl S g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (al g) (w579066 g)) (w143928.v873474 (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, w579066⟩, ge, sl⟩ h3 f a V w246706 sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : w529675 g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : w529675 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have w652000 : ∀ (b : w529675 g M), ∀ x ∈ b.B.X b.r, (f b).v657442.sd x + Module.finrank ℚ b.𝔲 = w457948 (w240665 b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, w780697⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, w496948 l x ∧ w228282.v482476 g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, w496948 l x ∧ w228282.v482476 g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 w271382 w200115 w056375 t E' e' h s1 s2 R w624511 w886459 using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p w119351 z0 => ?_⟩
  have no := w318652 a₀.G (f a).v657442
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := w246706; exact fun _ h => h.1
  have hp := VX w119351
  have s0 := w653150 (S := (f a).v657442) (K := w340002) a₀.G hp
  obtain ⟨W, w247127, w187560, w850106⟩ := w920557 a₀.G.f.w398042 no (w930344 M a.𝔲) s0 (w228282.w540491 w246706 w119351)
  obtain ⟨l, m1, x, n1, w570428, w074350⟩ := w780697 W w187560
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, w570428⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have w624511 := w624511 i; have w886459 := w886459 i
  rw [hl] at s1 s2 w624511 w886459
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, w623347, w331617, w709898⟩ := v117186 a₀ lv w749342 l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (w579066 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 w570428 hp s0 (w228282.w930791 _ _ hp) (w247127.trans w074350.1.2)
    (w228282.w540491 (w187158 (S := (f a).v657442) a₀.G hp) ((f a).spec.least p hp).1.2)
  have w747348 := (lx.2.2.1 b hb).1
  have ul : w228282.v482476 g a.𝔲 ≤ (l ⊓ w240665 a.𝔲 b).1 := le_inf w570428 le_sup_right
  have d1 := w156225 (X := a.B.X a.r) (𝓕 := w357546 (a.θ S)) (w060384 := w930344 M a.𝔲) ⟨_, b, w331617, ul, rfl⟩ w709898
  have d2 := w523262 a₀.G.f.w398042 no w074350
  obtain ⟨w087246, w105579, p', w358612⟩ := s2 b w747348
  have w043532 : p' ∈ (a.B.up (h i)).X a.r := ⟨w358612.2.1.1, w358612.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, w617143, w020316, -⟩ := w568053 a₀ lx.2.1 (w074350.1.2 hw)
    exact (w886459 w (VX (w187560.2.1 hw)) p' w043532).2 ⟨z, w020316, p', w884074 rfl, w358612.move l1 ((lx.2.2.1 b hb).2.1.ge w617143)⟩
  obtain ⟨w, w223984, y2⟩ := w354024 a₀.G a₀.k (f a).v657442 hp
  have w501625 := w228282.w604793 a₀.k.hRK ((f a).model.ne _ w223984.1) ((f ⟨_, _, w056375 i, a.B.up (h i)⟩).model.ne _ w043532) ((R i).mem _ _ (rel w (w247127 w223984))).2.2.1
  have w822701 : (f a).v657442.w293545 ((f a).v657442.v714144 w340002 p) = (f a).v657442.w627172 p := w368709 a₀.G a₀.k hp
  have w372155 : (f a).v657442.w293545 ((f a).v657442.v714144 w340002 p) ≤ (f a).v657442.w293545 W := mono a₀.G w247127
  refine ⟨i, p', W, w187560.1, w247127 (w228282.w930791 _ _ hp), w187560.2.1, rel, Nat.le_zero.1 (w501625.trans y2.le), lt_of_lt_of_le z0 (w822701.ge.trans w372155), ?_⟩
  have w556408 := (w544947 g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 w570428 w087246 w358612).1
  have w620099 := w652000 ⟨_, _, w056375 i, a.B.up (h i)⟩ p' w043532
  have w273586 := w652000 a p hp
  have w189549 : (f a).v657442.w293545 (w059429 M (v460018 l x)) + Module.finrank ℚ a.𝔲 = w457948 l x := (al a l x n1 w570428).2
  have w428878 : (f a).v657442.w293545 (w059429 M (v460018 (l ⊓ w240665 a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = w457948 (l ⊓ w240665 a.𝔲 b) b := (al a _ b w331617 ul).2
  have w942319 := (s2 x n1).2.1
  have w109605 : ((f a).v657442.w293545 (w059429 M (v460018 l x)) : ℤ) - (f a).v657442.w293545 W ≤
      (f a).v657442.w293545 (w059429 M (v460018 (l ⊓ w240665 a.𝔲 b) b)) - (f a).v657442.w293545 ((f a).v657442.v714144 w340002 p) := (d2.ge.trans w850106).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w822701 w556408 w620099 w273586 w189549 w428878 w942319 w109605 w624511 w623347
end w175273
