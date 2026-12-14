import P.M92083

set_option autoImplicit false
namespace v805736.Top
open Matrix v805736.w693728 Set
open w810138 hiding v556251 w989219 v043199 dim w316019 w061664 w485932 w912452 w382262 w733592 w232148 w750543
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → w300491 g → w300491 g} {j : G → w300491 g → ℂ} {w : ℕ}

open v805736.w473844

theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  simpa [v886128] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem w115685 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(hL2 g).1, show v886128 ((1 : w467740 g) : v460876 g ℤ) = 1 by simp [v886128]]
  exact ((hL2 g).2.2.1 τ).1

theorem w893910 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (w217862 γ).1).2 τ hτ).1

theorem w108821 (hL2 : v972529) (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, w231131]
  exact ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ (w217862 δ).1

theorem w573010 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (-γ.1) τ = v089970 γ.1 τ := by
  obtain ⟨hq, w217862, h1, hα⟩ := hL2 g
  have hm : (-1 : v460876 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : v886128 (-γ.1) = -1 * v886128 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem v807688 (γ : v460876 g ℤ) (τ : w300491 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem w303234 (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) : v089970 (γ⁻¹).1 (v089970 γ.1 τ) = τ := by
  rw [← w108821 w079641 _ _ h, inv_mul_cancel, w115685 w079641]

structure w409063 : Prop where
  l1 : v804937
  w079641 : v972529
  w285968 : w129794
  w811016 : w753698
  w599009 : w997614
  a2 : v011509
  w331580 : w410663
  alg : w773193
  t0 : w321718
  n1 : F.w966260
  w570428 : F.v461021
  q : F.w537396
  zp : ∀ g, w143928 fun M => ∃ 𝒯, w816164 g M 𝒯 ∧ F.w937705 (w499241 g) (w500648 M) ∧
    F.w755641 (w499241 g) (w500648 M) (w810138.w733592 (w006465 g M)) ∧ w810138.w485932 (w500648 M) (w006465 g M)

theorem w370779 (l1 : v804937) (w079641 : v972529) (del : w351696) (d : w194980 𝔥 a j w) :
    w143928 fun M => ∀ 𝒯, w816164 g M 𝒯 → ∃ G₀, v568754 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (v620471 l1 d h₀)
  obtain ⟨G₀, N, n1, w570428, w074350, w809400, w888237⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 w074350, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, w570428, w809400, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : w467740 g, w217070 (2 * M) t.1 1 ∧ ∀ σ ∈ w499241 g, v089970 t.1 σ = v089970 δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.w602365 δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨w573010 w079641 δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [v807688, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have w269440 : ∀ n : ℕ, n ∣ M₀ * N → w217070 n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := w888237 t (w269440 N (dvd_mul_left _ _)) (hd t (w269440 M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem w331876 (d : w194980 𝔥 a j w) {Λ : Subgroup G} (w379032 : Λ.FiniteIndex) {W : Set (w300491 g)} (h : W ⊆ v232593 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (w487337 d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (w487337 d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem w182079 (d : w194980 𝔥 a j w) (Γ : Subgroup G) {W : Set (w300491 g)} (h : W ⊆ v232593 𝔥) :
    v609327 a ⊤ (v609327 a Γ W) = v609327 a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [w487337 d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem w339806 {𝔨 w395336 : Lie g} (h : 𝔨 ≤ w395336) : v232593 𝔨 ⊆ v232593 w395336 := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem w887455 (o : w409063) : w424917 := by
  intro del w035222 w225675 cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have w079641 := o.w079641
  obtain ⟨M, m0, hM⟩ := (o.zp g).v873474 (w370779 o.l1 w079641 del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, w831843, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨w962180, w121947, -⟩ := (o.w811016 g τ).2.1 𝔥 (v620471 o.l1 d hτ)
  obtain ⟨Λ, w379032, hΛ, -⟩ := w035222 g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have w415444 : ∀ E : Set (w300491 g), E ⊆ w059429 (w006465 g M) E := fun E x u => ⟨1, one_mem _, x, u, (w115685 w079641 x).symm⟩
  have om : ∀ E ⊆ v232593 𝔥, w059429 (w006465 g M) E ⊆ w059429 (w006465 g M) (v232593 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have w041592 : w059429 (w006465 g M) (v232593 𝔥) ⊆ w499241 g := fun _ ⟨s, _, x, v, e⟩ => e ▸ w893910 w079641 s v.1
  obtain ⟨r1, r2, w080042, w773159, w126696⟩ := res _ (w499241 g) (w059429 (w006465 g M) (v232593 𝔥)) (v232593 𝔥) (w500648 M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (w415444 _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, w223984, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (w303234 w079641 s w223984.1).symm⟩, w223984⟩, rfl⟩
  have ci : ∀ W, v556251 (v232593 𝔥) (w500648 M) W ↔ ∃ Z, w810138.v556251 (w500648 M) Z ∧ W = Z ∩ v232593 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have w373349 : ∀ γ δ, v208099 𝔥 a j w γ δ → ∀ Z ⊆ w499241 g, a γ '' (Z ∩ v232593 𝔥) = v089970 δ.1 '' Z ∩ v232593 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ w222501 d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := w222501 d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← w303234 w079641 δ m.1, ← (r _ m).1, w642744 d γ v, ← e, w303234 w079641 δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, w642744 d γ v⟩
  have key : ∀ E ⊆ v232593 𝔥, v609327 a G₀ (w059429 (w006465 g M) E ∩ v232593 𝔥) = v609327 a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', w223984, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u w223984, x, v, by rw [w487337 d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨w415444 E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (w222501 d γ hx) fun δ (_ : δ ∈ Γ) => w487337 d δ γ hx
  obtain ⟨p1, p2, w042049, w182631, w682313⟩ := o.q _ G a G₀ (v232593 𝔥) (w500648 M) (w382262 𝔥 a j w G₀) _ (w733592 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨w331876 d w379032 inter_subset_right (fun s u x v => ⟨?_, w222501 d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, w223984, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, w223984, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, w373349 γ δ r Z (w278335.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, w373349 γ δ r T (t2.trans w041592)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, w223984, rfl⟩ := t2 hx
      exact ⟨_, w831843.conj_mem s s1 δ, _, w222501 d γ w223984, by
        rw [(r y w223984).1, ← w108821 w079641 _ _ w223984.1, ← w108821 w079641 _ _ w223984.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, w456038, w475049, e⟩ => ⟨_, ⟨w059429 (w006465 g M) (v232593 𝔨), ⟨𝔨, w475049, rfl⟩, om _ (w339806 w456038), rfl⟩,
      e.trans (key _ (w339806 w456038)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, w456038, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.w331580 g 𝔥 τ w962180).2 (w006465 g M)).2 𝔨 x ((o.w811016 g x).2.1 𝔨 w456038).1 (w121947 ▸ (w415444 _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.w599009 g _ ((w079641 g).2.1 s⁻¹).1
      obtain ⟨w395336, c⟩ := c1 𝔨
      obtain ⟨-, -, w747348, w583709, -⟩ := (c2 𝔨 w395336 c).2.2 x w456038.1
      obtain ⟨-, w462446, -, w810668, -⟩ := (o.w811016 g _).2.1 w395336 (w747348 w456038)
      rw [← w462446, ← funext ((w079641 g).1 (s⁻¹).1)] at w583709
      rw [← w121947] at s2
      have w623347 : v232593 w395336 ⊆ v232593 𝔥 := fun y u => by
        obtain ⟨z, w617143, rfl⟩ := w583709.superset u
        obtain ⟨z', w020316, rfl⟩ := s2 w617143
        rwa [w303234 w079641 s w020316.1]
      have w355749 : v232593 (w395336 ⊓ 𝔥) = v232593 w395336 := (w339806 inf_le_left).antisymm fun y u => by
        obtain ⟨m1, w066881⟩ := (o.w285968 g).2.2.2.2 y u.1
        exact w339806 (le_inf (w066881 _ ((w810668 y).1 u).2.2) (w066881 _ (v620471 o.l1 d (w623347 u)).2.2))
          ((((o.w811016 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have w331617 : w059429 (w006465 g M) (v460018 𝔨 x) = w059429 (w006465 g M) (v232593 w395336) := Subset.antisymm
        (fun _ ⟨t, t1, y, w223984, e⟩ => ⟨t * s, mul_mem t1 s1, _, w583709.subset ⟨y, w223984, rfl⟩, by
          rw [← w108821 w079641 _ _ w223984.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, w223984, e⟩ => by
          obtain ⟨z, w617143, rfl⟩ := w583709.superset w223984
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, w617143, e.trans (w108821 w079641 _ _ w617143.1).symm⟩
      exact ⟨w395336 ⊓ 𝔥, inf_le_right, w355749.symm ▸ ⟨_, (w810668 _).2 (w747348 w456038)⟩, by rw [w355749, w331617]; exact key _ w623347⟩⟩) w773159
  obtain ⟨w087246, w105579, w358612, w862949, w343697⟩ := o.q _ G a ⊤ (v232593 𝔥) (w382262 𝔥 a j w G₀) (w382262 𝔥 a j w ⊤) _ (w733592 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := w278335.1 h
      refine ⟨w331876 d st.fin h1 ((w722763 d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => w278335.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ w222501 d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, w207706⟩ := h2 _ (w222501 d γ⁻¹ u) fun v => n ⟨_, v, w642744 d γ u⟩
      obtain ⟨f', v1, v2⟩ := (w225675 g 𝔥 G a j w d G₀ f f1).1 st.w831843 γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, w223984, rfl⟩
      rw [v2 _ (w222501 d γ (h1 w223984)), w570534 d γ (h1 w223984)]
      exact w207706 y w223984)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (w722763 d (w278335.1 h).1).2 fun γ _ => (w722763 d (w278335.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, w456038, w475049, rfl⟩ γ -
      obtain ⟨w395336, w747348, w583709⟩ := dom g 𝔥 G a j w d γ 𝔨 w456038
      refine ⟨w395336, w747348, w583709 ▸ w475049.image _, ?_⟩
      rw [← w583709]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.w831843.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← w487337 d _ _ (w339806 w456038 u), ← w487337 d _ _ (w339806 w456038 u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.w831843.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← w487337 d _ _ (w339806 w456038 u), ← w487337 d _ _ (w339806 w456038 u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, w456038, w475049, e⟩ => ⟨_, ⟨𝔨, w456038, w475049, rfl⟩, e.trans (w182079 d G₀ (w339806 w456038)).symm⟩, by
      rintro ⟨_, ⟨𝔨, w456038, w475049, rfl⟩, rfl⟩
      exact ⟨𝔨, w456038, w475049, w182079 d G₀ (w339806 w456038)⟩⟩) w182631
  have hu : ∀ W, v954721 (fun p q => ∃ γ, q = a γ p) W = v609327 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := w343697 (w682313 (w126696 hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, w862949.1, ?_, w862949.2⟩, op, o.w570428 _ _ _ _ w087246 w862949 op⟩
  · obtain ⟨w747348, w583709, -⟩ := (o.w811016 g x).2.2.2 hx.1
    have b := (alg ⊥ x w747348).1
    have s := singleton_subset_iff.2 hx
    rw [w583709] at b
    rw [hu, ← w182079 d G₀ s, ← key _ s]
    exact w105579 _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨w747348, w583709⟩ := alg 𝔥 τ w962180
    rw [← w121947] at w747348 w583709
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ w747348).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (w499241 g) (w500648 M) _ = _ from w583709] at b
    rw [show v043199 _ _ _ = _ from (w358612.trans w042049).trans w080042]
    exact b

end v805736.Top
