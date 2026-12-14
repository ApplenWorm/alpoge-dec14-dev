import P.M18963
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : v893965 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def v921748 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[v436134 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem w253640 (hP : w435401) (I : v167553 g M m) (O : ValuationSubring L) (σ : L ≃ₐ[v436134 T] L) (l : ℕ) (v v' : w662671 g ℤ)
    (t : w568236 g M) : ((v921748 G T ξ O (v163401 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (w870515 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (v921748 G T ξ O (v163401 _ σ)) ↔ w870515 (ξ I.ζ) G.U G.U' (v132842 O σ)) ∧
    (v747052 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (v921748 G T ξ O (v163401 _ σ)) t ↔
      v747052 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (v132842 O σ) t) :=
  ⟨(hP g M _ _ (v163401 (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (v132842 O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem w973235 (hP : w435401) (I : v167553 g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[v436134 T] L} {l : ℕ} {c₀ : w529675 g M}
    {p : w355979 g n m} (h : w484119 G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : w662671 g ℤ) (t : w568236 g M) :
    ((v921748 G T ξ (O.comap G.j) (v163401 _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (w870515 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (v921748 G T ξ (O.comap G.j) (v163401 _ σ)) ↔
      w870515 (p.2.2 I.ζ) (v482476 l c₀ (v379739 p.2)) (v482476 l c₀ (v405800 p.2)) O) ∧
    (v747052 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (v921748 G T ξ (O.comap G.j) (v163401 _ σ)) t ↔
      v747052 l v v' (p.2.2 I.ζ) (p.2.2 I.z) (v482476 l c₀ (v379739 p.2)) (v482476 l c₀ (v405800 p.2)) O t) := by
  have e1 : v482476 l c₀ (v379739 p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : v482476 l c₀ (v405800 p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (v163401 (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem v145570 {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem w668241 : w805224 := by
  intro w861064 w596180 w327405 w621336 w027384 w565575 w333691 w714186 w209681 w807293 w998696 w198613 w377134 w126156 w681299 w428395 w662960 w563344 hJ2 w605446 w887311 g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, w596180⟩ := w596180 g M m n lv
  obtain ⟨c2, w327405⟩ := w327405 g M m n lv
  obtain ⟨w915672, w861064⟩ := w861064 g c2 (Fin n)
  obtain ⟨_, w621336⟩ := w621336 g M m n lv.1 M0
  obtain ⟨_, w807293⟩ := w807293 g M m n lv
  refine ⟨(c1 + 1) * w915672 + 1 + (c1 + 1) + M + w915672, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD w512847 w437290 w573381 hN
  have w468464 := hD.two
  have w857491 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨w275744, 𝒮, Γ, ρ, hC, s, hs, s1, s2, w624511, w886459⟩ := w596180 L I c₀ t τ τ' S X Z T ξ ev N hD ((w857491 (by omega)).trans w512847)
  replace hC := hC.mono (w857491 (Nat.le_add_right c1 1))
  have w497214 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, w443008, R, hP, hG⟩ := w861064 (Fin m) (X ^ (c1 + 1) : ℕ) (v132272 w275744) 𝒮 Γ ρ (by exact_mod_cast w468464.trans w497214)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) w275744, by simp [v132272]⟩ hC.w511153 hC.hs hC.conn hC.w683382 hC.four hC.w312549
    (w327405 L I c₀ S X Z T ξ ev N _ w275744 𝒮 Γ ρ hD.mod w468464 w497214 hC)
  have hL := w377134 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ w275744 𝒮 Γ ρ r y k β w443008 R hD hC hP
  have hκ : ∀ i, ∃ κ : w467740 g, (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ w006465 g M ∧ w217070 32 κ.1 1 ∧
      ∃ b, w814753 M (sym b) c₀ ≠ 0 ∧ w977758 (fun u => w701003 false (β i u).1) b ∧
        w977758 (fun u => w701003 true (β i u).1) (w177209 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have w959722 : ∀ i, ξ i ∈ w377109 T := fun i => w239502 hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := w892296 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, w250134.v939105 ev (w959722 _) (w250134.w713358 _ w959722 Q), hD.mod.w362701, e, zero_mul]
    exact (hC.w511153.mem s hs).1 (by simp [w965520, v132272, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.w362701, e, w250134.v767216])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) w497214)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (w701003 false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ w437290) w573381 hN' with w387345 | ⟨w219439, w217272, w825977, hl⟩
  · left
    rw [s2'] at w387345
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := w387345
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨w275744, w219439, hC.nd, hC.deg.trans (w857491 (by omega)), w217272, (w238551 w468464 w825977).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp w900349 w688841 => ?_⟩
  have w805183 : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (w857491 (by omega))) w688841
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) →
      w046834 K w915672 fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨w744651, c₁⟩ | t
    · obtain ⟨w456038, w475049, b, -, w303567⟩ := hκ i h rfl
      refine (hl l lp w900349 i).1 ⟨b, w303567⟩ (fun e => S0 ?_) v'
      have w952840 : w701003 false s.2.1 ∈ w468798.w624951 g := (hC.w715738 s hs).1.1
      have e2 : τ' = v089970 (κ i).1 τ := by
        rw [← w624511, ← s2', v405800, e]
        exact ((w605446 g _).2 _ ((hJ2 g).2.2.2 _ _ w952840).1).2.1
      obtain ⟨-, _, hk⟩ := w428395 g M lv c₀ (κ i) w456038 fun a b => dvd_trans (by norm_num) (w475049 a b)
      rw [← hD.mod.w362701, hD.ty.2.2.2.1, w250134.v701206 ev (w959722 _) (w959722 _), hD.mod.w362701, hD.mod.w362701,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp w900349 i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, w615437, w652802, hO, w230038⟩ := w209681 n r y hP.pos hP.ind
  have uH := w230038.1
  obtain ⟨q₀, hq₀⟩ := w887311 _ _ _ _ 𝒮 Γ hC.w511153 hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, w117176, hφ, hσ⟩ := w027384 g M m n lv L I c₀ T ξ _ w275744 𝒮 Γ ρ l hb w959722 hC lo _ hq₀ w615437
  obtain ⟨w521630, e1, -⟩ := hφ s hs
  have eT : (fun j => val w521630 (T j)) = fun j => val ev (T j) := funext fun j =>
    (w892296 (fun j => val w521630 (T j)) j).symm.trans (by rw [← e1.1, s1, w892296])
  haveI := (w807293 L I c₀ S X Z T ξ ev N l G hD.mod w468464 lp.pos ok).1
  have w348785 : ∀ a, G.U a ∈ w377109 T ∧ G.U' a ∈ w377109 T := fun a => by
    have := (w621336 L I c₀ S X Z T ξ ev N l G hD.mod w468464 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨w239502 p0 (by push_cast; exact this.1), w239502 p0 (by push_cast; exact this.2)⟩
  have w628036 : w250134.Over (w059768 T) (MvPolynomial.X 0) (w652802.comap G.j) := fun x => by
    have e : G.j (w059768 T x) = w059768 (fun i => w617739 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (w059768 T) = w059768 fun i => w617739 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun w117176.1 (finSuccEquiv n i)
        rw [w892296] at this
        simpa [w059768] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(w662960 g M L ℂ G.j w652802 l v v 0 (w059768 T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (w617739 r y u₀, w468274 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.w511153.w050415 _ γ.2 _ ((hP.w059037 i).2 u₀ uH)
  choose σ σa w357966 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), w468274 (x * a).1 (β i u₀) = w468274 x.1 (w468274 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.w059037 i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), v163401 (G.K T ξ) (σ i a) = v163401 (G.K T ξ) (σ i' b) →
      v163401 (G.K T ξ) (σ i (x * a)) = v163401 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)] at e ⊢
    have pa := (hC.w715738 _ (mem i a)).1
    have pb := (hC.w715738 _ (mem i' b)).1
    simp only [v233583, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.w163620 x _ (mem i a)).1, (hC.w163620 x _ (mem i a)).2, (hC.w163620 x _ (mem i' b)).1,
      (hC.w163620 x _ (mem i' b)).2]
    exact ⟨e.1, w748833 w428395 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      w748833 w428395 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, w478572⟩ := w871586 ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have w969852 : ∀ i (a : Γ), ∀ h ∈ H, v163401 (G.K T ξ) (σ i (h * a)) = v163401 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)]
    have pa := (hC.w715738 _ (mem i a)).1
    simp only [v233583, Prod.mk.injEq]
    rw [mul, (hC.w163620 h _ (mem i a)).1, (hC.w163620 h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := w428395 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := w428395 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (w478572 h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (w478572 h hh _)⟩
  obtain ⟨I₀, hI⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
    ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 _ σ
  have hI' : (⋃ i, Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := w565575 g M m n lv L I c₀ T ξ _ w275744 𝒮 Γ ρ l G hb w959722 w348785 hC lp.pos ok hφ s' h1
      obtain rfl : w617739 r y u₀ = w := w117176.1.trans (by simpa only [w250134.w521144] using up.1.symm)
      obtain ⟨β', w747348, rfl⟩ := hP.w668957 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' w747348
      exact ⟨i, ⟨γ, hγ⟩, (w344230 G T ξ (w357966 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨w459039, w367924⟩ := w333691 n L T hb (G.K T ξ) _ I₀ w628036 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (w357966 i 1).2.1 I.z
    rw [this]; simpa using x0
  have w829096 : ∀ i, w652802.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s := fun i h => by
    have w465623 := (w198613 g M m n lv L I c₀ T ξ _ w275744 𝒮 Γ ρ r y (β i) hb w959722 hC (hP.w059037 i)).1 I.z
    obtain ⟨s, -, h2⟩ := w714186 _ r y _ w465623 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (w230038.2.2 _ _ _ _ (w377019 r y).1 w465623 (w377019 r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have w473494 := fun i (γ : Γ) v' (h : w652802.valuation ((β i u₀).2 I.z) < 1) =>
    w563344 g M m n lv L I c₀ t X T ξ _ w275744 𝒮 Γ ρ r y (β i) (w443008 i) l (R i) γ (κ i) u₀ w652802 v v' hb w959722 hD.ty x0 hC (hP.w059037 i)
      w230038 (z0 i) lp w805183 (hP.w443008 i).1 (hP.w443008 i).2.2 (hP.w317477 i false).1 (hP.w317477 i false).2 (hκ i (w829096 i h))
  refine ⟨G, w521630, w652802.comap G.j, { hD with mod := { hD.mod with
      w362701 := fun i => by rw [← e1.2.1 i, w886459]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← w624511]; exact e1.2.2,
    w998696 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ w275744 𝒮 Γ ρ l G hD hC lp lo ok, w628036, fun w344057 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := w459039 (v163401 _ s')
    have e : v921748 G T ξ (w652802.comap G.j) (v163401 _ s') = v921748 G T ξ (w652802.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := w253640 G T ξ w662960 I (w652802.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := w973235 G T ξ w662960 I w652802 (w357966 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((w473494 i γ v (b.1.1 (a.1.2 h))).1 w344057))
  · obtain ⟨B, hB⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
      (v921748 G T ξ (w652802.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        v747052 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (v921748 G T ξ (w652802.comap G.j) ι) t
    have sat : v795985 (w652802.comap G.j) B := fun ι h ι' h2 => by
      have e : v921748 G T ξ (w652802.comap G.j) ι = v921748 G T ξ (w652802.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := w681299 _ k K w915672 (fun i => Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := w367924 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : w915672 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (v436134 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ w915672 * I₀.card * Module.finrank (v436134 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : w652802.valuation ((β i u₀).2 I.z) < 1
        · exact w126156 Γ _ (fun γ => v163401 (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K w915672 H (eqv i i) (w969852 i) (fun a ha => (w473494 i a v' h).2
            ((w973235 G T ξ w662960 I w652802 (w357966 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (w829096 i h))
        · have : ((B : Set _) ∩ Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((w973235 G T ξ w662960 I w652802 (w357966 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := w253640 G T ξ w662960 I (w652802.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end w810138.w527224
