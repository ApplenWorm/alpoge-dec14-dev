import P.M58825
import P.M68205
import P.M82823
import P.M63826
import P.M40075
import P.M72037
import P.M58583
import P.M36957
import P.M51503
import P.M11620
import P.M76948
import P.M84665
set_option autoImplicit false
noncomputable section
attribute [local irreducible] w299695.E
section
namespace w810138.w527224
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
set_option maxHeartbeats 800000 in
theorem w616674 : w296383 → w017449 → w721227 → w805687 → w865545 → w296086 → w964849 → w840114 → w547983 → w969794 → w120049 → w630782 → w719631 → w947552 → w837773 →
    w550012 → w435401 → w505611 → w468798.w153466 → w468798.w490032 → w468798.w106873 → w788443 := by
  intro w861064 w596180 w327405 w621336 w027384 w565575 w333691 w714186 w209681 w807293 w998696 w198613 w377134 w126156 w681299 w428395 w662960 w563344 hJ2 w605446 w887311 g M m n lv R₀ hR w706792 hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, w596180⟩ := w596180 g M m n lv R₀ hR w706792 hm₀ hn₀
  obtain ⟨c2, b₂, w327405⟩ := w327405 g M m n lv R₀ hR w706792 hm₀ hn₀
  obtain ⟨w915672, b₃, w861064⟩ := w861064 g c2 (Fin n) _ (hR.E 5) (w299695.w718892 5 w706792.1.w131021) b₂ (w299695.w718892 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [w299695.w579519] at b₃
  obtain ⟨_, w621336⟩ := w621336 g M m n lv.1 M0
  obtain ⟨_, w807293⟩ := w807293 g M m n lv
  refine ⟨(c1 + 1) * w915672 + 1 + (c1 + 1) + M + w915672, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 17) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 17) b₃)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 17 w706792.1.le.1)
    refine w299695.up (w299695.v791119 (k := 17) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), ?_⟩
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
end

section
namespace w810138.w527224.w456837
open Matrix Complex
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w645496 (w870640 w231743 v489348)
set_option maxHeartbeats 1600000 in
theorem w594801 (n c2 w915672 w905775 w383179 w550517 R₀ : ℕ) (hR : w299695.w524132 R₀) (w791763 : n ≤ R₀) (w332547 : c2 ≤ R₀) (w804682 : w915672 ≤ R₀) (w883007 : w905775 ≤ R₀) (w206952 : w383179 ≤ R₀) (w332680 : w550517 ≤ R₀) :
    ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ w387513 n c2 X ^ w550517 → N ≤ (X + l) ^ w905775 →
    w461042 n c2 w383179 X l ((X + l) ^ w915672) N ≤ X ^ c := by
  have hR₁ : w299695.w086616 _ (w971688 n) := ((w299695.w086616.const _).mul w299695.w086616.v011996).mul w299695.w086616.v011996
  have hK : w299695.w086616 _ (w413455 n c2) := ((w299695.w086616.const _).mul (hR₁.mul (((w299695.w086616.const (n + 4)).add
    (((w299695.w086616.v011996.pow c2).add (w299695.w086616.const 1)).mul hR₁)).pow n))).add (w299695.w086616.const 1)
  have hY : w299695.w086616 _ (w387513 n c2) := (((w299695.w086616.v011996.add hK).pow c2).add (w299695.w086616.v011996.pow c2)).add w299695.w086616.v011996
  have hl : w299695.w086616 _ (fun X => w387513 n c2 X ^ w550517) := hY.pow w550517
  have hW := (w299695.w086616.v011996.add hl).pow w915672
  have hN := (w299695.w086616.v011996.add hl).pow w905775
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (w299695.w086616.const 2)).pow w383179
  have hD := (w299695.w086616.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := w299695.w086616.ex <| (((hN.mul hD).add (hN.mul (hE.add (w299695.w086616.const 1)))).add
    (((w299695.w086616.v011996.mul (hE.add (w299695.w086616.v011996.mul hD))).add w299695.w086616.v011996).add hl)).add (w299695.w086616.v011996.pow c2)
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w791763)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w332547)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w804682)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w883007)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w206952)
    have w623347 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w332680)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible exact w623347 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + w387513 n c2 X ^ w550517) ^ w905775 := h2.trans (by gcongr)
  have h4 : (X + l) ^ w915672 ≤ (X + w387513 n c2 X ^ w550517) ^ w915672 := by gcongr
  generalize (X + l) ^ w915672 = W at h4
  unfold w461042 w864189
  beta_reduce
  gcongr
theorem w003531 (w611673 : w250134.w383571) (hST : w250134.w907405) (w833823 : w788443) (hH : w969687) (hD : w455825) (w544482 : w818717) (w199738 : w642110) (w069827 : w026662)
    (w219397 : w895880) (hP : w781503) (g M m n : ℕ) (lv : v080436 g M) (R₀ : ℕ) (hR : w299695.w524132 R₀) (w706792 : w299695.w534818 g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M) (τ τ' : w300491 g) (k : w870640) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : w662671 g ℤ)
    (v' : ℕ → w662671 g ℤ) (𝒬 : Finset ℕ), w704127 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    w261936 𝔥 τ → v547096 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → w902096 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (v482476 l c₀ τ) (v482476 l c₀ τ') O t) →
    v721114 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, w833823⟩ := w833823 g M m n lv R₀ hR w706792 hm₀ hn₀
  obtain ⟨w915672, b₃, hH⟩ := hH g M m n lv.1 (w833992 lv) R₀ hR w706792.1.w131021 w706792.1.le.1 hm₀ hn₀
  obtain ⟨w905775, b₄, hD⟩ := hD g M m n lv R₀ hR w706792 hm₀ hn₀
  obtain ⟨w383179, w758661, w611673⟩ := w611673 n R₀ hR hn₀
  obtain ⟨w550517, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, w993495, hc⟩ := w594801 n c2 w915672 w905775 w383179 w550517 _ (hR.E 20) (w299695.w718892 20 hn₀) b₂ (w299695.up b₃) (w299695.up b₄) (w299695.up w758661) (w299695.up b₆)
  rw [w299695.w579519] at w993495
  refine ⟨c, w993495, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd w512847 hz w437290 hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ w758661 b₆ w993495
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (w413455 n c2 X) hd (w009678.trans w512847) w437290 hpr hN₀ with
    h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w920146 h (by exact_mod_cast w009678))
  right
  obtain ⟨l, lp, w545725, w369714, w900349⟩ := hP (w387513 n c2 X) w219439 (w468464.trans (Nat.le_add_left _ _)) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have w117843 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) w545725
  obtain ⟨G, w521630, O, hd', ok, hto, sep, w628036, hex, hB⟩ := hl l lp w900349
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) w545725)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ w521630 N l G hd'.mod w468464 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ w521630 N l G hd'.mod w468464 lp.pos ok
  have hF := hc X w468464 l _ w369714 hN
  have w314287 : 0 < Module.finrank (v436134 T) (G.K T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + l) ^ w915672 := pow_pos (by omega) _
  have w548497 : X ^ w915672 ≤ (X + l) ^ w915672 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis κ x ((X + l) ^ w915672) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono w548497 (pow_le_pow_right₀ one_le_two w548497)) w513829 w485398 sep w628036 sat
    (w514484 w314287 w492572 hBc)
  have w795580 : w250134.v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + l) ^ w915672 = W at hF w492572 hψ w240374
  have w121947 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have w717726 : N₁ * W * w971688 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold w971688; ring
  rw [w121947] at hψ
  change w357067 T (ψ : L) _ (2 ^ w864189 n w383179 X W N₁) at hψ
  rw [w717726] at w240374
  unfold w461042 at hF
  have w109557 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ w240374 w109557
  generalize w864189 n w383179 X W N₁ = E at hF hψ
  have x0 : val w521630 (ψ : L) ≠ 0 := fun e => w155750 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ w521630 ψ D E N₁ Z hd'.mod.indep hψ w795580 (by omega) (by omega) e))
  have w971503 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w069827 m _ L _ X Z T ξ w521630 N ψ D _ hd'.mod w971503 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := w219397 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, w069785⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, w961203, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (w559312 _ O' _).1 wp
      have w797555 : ¬ p ∣ N := fun h => w069785 (h.mul_right _)
      have w753680 := w867645 O' vp pp w797555
      have w986743 : O'.valuation (2 * N : ℂ) = 1 := by
        have := w867645 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) w797555
        simpa using this
      have hM' := hM O' rfl l lp w117843 (by rintro rfl; exact w069785 (Dvd.intro_left _ rfl))
      refine w199738 m n L _ X Z T ξ w521630 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 w628036 w753680 w961203 fun σ h1 h2 => ?_
      exact w240374 _ (hB σ h1 (w544482 g M m n lv L I c₀ t τ τ' _ X Z T ξ w521630 N l G v (v' l) O' (v132842 O σ) hd' lp odd ok hto
        hz' w986743 w961203 hM' (w475558 w628036 σ) ((w559312 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := w997000 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) w109557)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := w959417 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have w624511 := w816603 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have w886459 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem w621749 : w250134.w770768 → w250134.w383571 → w250134.w907405 → w714730 → w788443 → w969687 → w455825 → w818717 → w642110 → w026662 → w895880 → w781503 → w891636 := by
  intro h2 w611673 hST w443249 w833823 hH hD w544482 w199738 w069827 w219397 hP g M m lv R₀ hR₀ w706792 hm₀
  choose cn w791763 w621878 using fun n => w003531 w611673 hST w833823 hH hD w544482 w199738 w069827 w219397 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (w706792.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := w443249 g M m R₀ hR₀ w706792.1.w131021 w706792.1.le.2 hm₀
  obtain ⟨C, b₂, w821773, hC⟩ : ∃ C, C ≤ w299695.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, w299695.up b₁,
    fun n hn => by have := w791763 n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (w299695.w718892 21 hm₀) b₂
  rw [w299695.w579519] at b₃
  refine ⟨C' * (C + 1), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) b₂)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 29) b₃)
    refine w299695.up (w299695.v791119 (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz w437290 hpr w260135 hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ w791763
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) w260135 with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    have s1 := w959417 𝒬 w979360 fun p hp => by
      obtain ⟨pp, -, w, wp, w961203, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := w867645 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (w250134.w713358 w w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := w816603 (a := P ^ C') w979360 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have w624511 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have w468464 : 2 ≤ X := w260135.trans w390683
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left w763171 _)
    exact_mod_cast this
  rcases w621878 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨w468464, mod, w157548, hat, hR _ L _ X _ T ξ ev N' I t mod w468464 (up _ w821773) (w584219 (algebraMap k ℂ) his w390683)⟩
    (up _ (hC n nm)) hz w437290 hpr (hk.trans w390683) (hN.trans (Nat.pow_le_pow_right two_pos w390683)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, w961203, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, w961203, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt w390683 hl)⟩) with h | h
  · exact .inl (w920146 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 w390683)) top))
end w810138.w527224.w456837
end

section
namespace w810138.w527224.w456837
open Matrix Complex NumberField IsDedekindDomain
open w810138.w645496 (w870640 w231743 v489348)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem w764754 (g M : ℕ) : ∃ (m : ℕ) (I : v167553 g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : w529675 g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (w529675 g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 w911673 h7 w376869 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem w186875 (hC : w891636) (hH : w064731) (g M m : ℕ) (lv : v080436 g M) (R₀ : ℕ) (hR : w299695.w524132 R₀)
    (w706792 : w299695.w534818 g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 31 R₀ ∧ ∀ (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M)
    (τ τ' : w300491 g) (k : w870640) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (v' : ℕ → w662671 g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → w588642 I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → w261936 𝔥 τ → v547096 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → w902096 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (v482476 l c₀ τ) (v482476 l c₀ τ') O t) →
    v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR w706792 hm₀
  obtain ⟨c', e₁, hc⟩ := w299695.w086616.ex <| ((((((w299695.w086616.const (m * (4 ^ g + 4))).mul ((w299695.w086616.v011996.pow 2).mul w299695.w086616.v011996)).add (w299695.w086616.v011996.pow 2)).add w299695.w086616.v011996).add
    (w299695.w086616.const (M + 2 * g))).pow c).add ((w299695.w086616.const (m * 2)).mul (w299695.w086616.v011996.pow 2))
  refine ⟨c', (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 30) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 30 hm₀)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 30 w706792.1.w131021)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 30 w706792.1.le.1)
    refine w299695.up (w299695.v791119 (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz w437290 hpr w260135 hk hN hy hQ => ?_⟩
  have hc := hc P w260135
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (w584219 (RingHom.id k) his PQ) hz w437290 hpr (w260135.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, w961203, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, w961203, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (w920146 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have w413276 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left w413276 n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end w810138.w527224.w456837
end

section
namespace w810138.w527224.w456837
open Matrix Complex NumberField
open w810138.w645496 (w870640 w231743 v489348)
variable {g M : ℕ}
theorem w736484 (hC : w891636) (hH : w064731) (h1 : w401313) (w513829 : w102575) (w404670 : w744651) (lv : v080436 g M) (R₀ : ℕ) (hR : w299695.w524132 R₀)
    (w706792 : w299695.w534818 g M R₀) : ∃ c : ℕ, c ≤ w299695.E 32 R₀ ∧ ∀ (τ : w300491 g) (k : w870640)
    [NumberField k] (c₀ : w529675 g M) (u : w529675 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (T : Finset (w529675 g M))
    (φ : k →+* ℂ) (c₁ : w529675 g M) (𝒬 : Finset ℕ) (H : ℝ), w231743 M k τ → w814753 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = v455516 M c₀ τ c) → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, w588463 k u T φ c₁ p) →
    v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := w764754 g M
  obtain ⟨c, b₁, hw⟩ := w186875 hC hH g M m lv _ (hR.E 1) (w706792.mono (w299695.w633640 1 R₀)) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w706792.1.le.2)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  rw [w299695.w579519] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H w660186 n0 hu w437290 hpr w260135 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := w833992 lv
  obtain ⟨w617143, w574720⟩ := w064272 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, w713276, w139639, w115776, O₁, σ₁, w896771, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have w398046 := w853338 in₁ (w867645 O₁ w896771 w139639 fun h => ((Nat.Prime.dvd_mul w139639).1 h).elim
    (fun h => w115776 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => w115776 (w139639.dvd_of_dvd_pow h)) w617143
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (w404670 g M M0 lv.2.2.1).1 σ₁ (by rw [← w574720, map_pow, w398046]) τ w660186.1
  have hs' : ∀ c, w814753 M τ' c = s * σ₁ (w814753 M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = v455516 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, v455516, v455516, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := w746292 k φ
  obtain ⟨y, yz, w884323, w816662, w443500, w619415, w090252, w661104, -, w264725⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, w660186.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => w713276 (by rw [← hι, ← hι', e])
  have hat : w588642 I c₀ τ τ' fun i => y i :=
    ⟨w660186.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [w884323, hι],
      fun c => ⟨by simp only [w619415, hι, hu], by simp only [w090252, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [w816662, w619415]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [w443500, w090252]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, w619415, w090252]
    · rw [yz, w619415, w090252, w661104, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (w584219 (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) w437290 hpr
  have w237790 : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul w237790 (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) w079641
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have w087246 : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have w105579 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have w358612 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have w650935 : ι ⟨_, w660186.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext w617143
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) w437290 hpr w260135
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (w264725 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [w614157 w533896 w650935]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, w910292 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, w711549, hφ, un, mem, w382937⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact w711549 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have w293545 : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have w316179 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have w961203 : ∀ i, (y i : ℂ) ∈ O := by
    refine w264725 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using w293545 c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (w536944 O w533896 w617143).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one w316179]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (w293545 c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (w382937 c) zero_le
  refine ⟨pp, w160568 lv pM, O.comap (algebraMap k' ℂ), (w559312 _ O _).2 (by simpa using vp), w961203,
    (w559312 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', w688585, hσ'⟩ := w513829 k' O O' σ e.symm w711549
  have w568545 : O'.valuation (p : ℂ) < 1 := by
    have := (w559312 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, w559312] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (w578331 pp lp pM hl w568545) (fun i => ?_) w688585 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := w961203 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [w619415, w090252, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem w922971 (hC : w891636) (hH : w064731) (h2 : w845030) (lv : v080436 g M) (R₀ : ℕ) (hR : w299695.w524132 R₀)
    (w706792 : w299695.w534818 g M R₀) : ∃ c : ℕ, c ≤ w299695.E 32 R₀ ∧ ∀ (τ : w300491 g) (k : w870640)
    [NumberField k] (c₀ : w529675 g M) (u : w529675 g M → k) (𝔥 : Lie g) (N P : ℕ) (v : w662671 g ℤ) (a : w529675 g M → ℕ)
    (c₁ : w529675 g M) (𝒬 : Finset ℕ) (H : ℝ), w231743 M k τ → w814753 M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = v455516 M c₀ τ c) → w261936 𝔥 τ → v547096 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, w590911 T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, w678882 k u a c₁ p) → v721114 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := w764754 g M
  obtain ⟨c, b₁, hw⟩ := w186875 hC hH g M m lv _ (hR.E 1) (w706792.mono (w299695.w633640 1 R₀)) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 w706792.1.le.2)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  rw [w299695.w579519] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H w660186 n0 hu w437290 hpr w260135 hk hN H0 hh ⟨T, hT, w744651⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := w833992 lv
  obtain ⟨w617143, -⟩ := w064272 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, w884323, -, -, w619415, w090252, w661104, w170230, w264725⟩ := hI k (u c₁) ⟨_, w660186.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : w588642 I c₀ τ τ fun i => y i :=
    ⟨w660186.1, w660186.1, n0, n0, by simp only [w884323], fun c => ⟨by simp only [w619415, hu], by simp only [w090252, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, w619415], fun c => by rw [w619415, w090252], fun c hc => by simpa [w619415] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using w744651 c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [w619415, yz, w661104, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [w661104, w170230]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have w047994 : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have w087246 : H ≤ P * H := le_mul_of_one_le_left H0 w047994
  have w105579 : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have w358612 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w650935 : (⟨_, w660186.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext w617143
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) w437290 hpr w260135
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (w264725 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [w614157 w533896 w650935]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, w910292 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, w910292 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, w837908, w553975, w382937, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' w553975.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 w837908))
  refine ⟨pp, w160568 lv pM, w, vp, w264725 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (w536944 w w533896 w650935).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' w553975 a0.ne', fun O e l lp Pl w805183 hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π w660186 n0 w437290 hpr lp w805183
    (w578331 pp lp pM hl (by simpa using (w559312 _ O _).1 vp)) π.2 (fun e => w837908 (Subtype.ext e))
    ((w559312 _ O _).1 w553975) (fun x hx h => (w042375 _ O ⟨x, hx⟩ π).1 (w382937 _ ((w559312 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((w042375 _ O _ _).1 e1.le) ((w042375 _ O _ _).1 e1.ge)
end w810138.w527224.w456837
end

section
namespace w810138.w527224.w456837
open Matrix Complex NumberField
open w810138.w645496 (w870640 w231743 v489348)
variable {g M : ℕ}
theorem w821311 : w891636 → w401313 → w845030 → w102575 → w710439 → w064731 → w744651 → w311857 → w777587 → w269973 := by
  intro hC h1 h2 w513829 hB hH hT h5 _ g M lv R₀ hR w706792
  classical
  obtain ⟨c1, b₁, w633870⟩ := w736484 hC hH h1 w513829 hT lv R₀ hR w706792
  obtain ⟨c2, b₂, w485342⟩ := w922971 hC hH h2 lv R₀ hR w706792
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w529675 g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using w706792.1.le.2
  have w191004 : w299695.w086616 _ (w129223 q) := (((w299695.w086616.const 3).mul w299695.w086616.v011996).mul (w299695.w086616.const _)).add (w299695.w086616.const 1)
  have w069785 : w299695.w086616 _ (w684781 q) := ((w299695.w086616.const q).mul ((w299695.w086616.const _).mul (w299695.w086616.v011996.mul (w299695.w086616.const q)))).add
    ((w299695.w086616.const q).mul ((w191004.pow q).mul (w299695.w086616.const q)))
  have w462872 : w299695.w086616 _ (w974970 q) := ((((w299695.w086616.const 3).mul w299695.w086616.v011996).mul w069785).add w191004).add w299695.w086616.v011996
  obtain ⟨c, e₁, hc⟩ := w299695.w086616.ex <| (w069785.add (w299695.w086616.const 1)).mul (w462872.pow (c1 + c2))
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 32) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 32) b₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 32 b₃)
    refine w299695.up (w299695.v791119 (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 w660186 n0 hy w437290 hden w260135 w160042 AP hk hN hQ => or_iff_not_imp_left.2 fun w131407 => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (w115923 w437290.1)).2.2.2.1 N).1 hden
  have hc' : ((w684781 q P : ℝ) + 1) * (w974970 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P w260135
  have PQ : P ≤ w974970 q P := Nat.le_add_left _ _
  have w377109 : w129223 q P ≤ w974970 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have w413276 : (1 : ℝ) ≤ w974970 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < w129223 q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have w492572 : (0 : ℝ) ≤ (w974970 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (w974970 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ w684781 q P * (w974970 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (w974970 q P : ℝ) ^ c1 ≤ (w974970 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ w413276 (Nat.le_add_right _ _)
  have t2 : (w974970 q P : ℝ) ^ c2 ≤ (w974970 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ w413276 (Nat.le_add_left _ _)
  have w040275 : ∀ c, y c ≠ 0 ↔ w814753 M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, v455516, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = v455516 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, v455516, v455516, v455516, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, w744651⟩ : ∃ T₀, w590911 T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, w228200⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.w344779 τ w660186.1
    exact ⟨T, (w228200 T).1 hT, fun c hc => (w040275 c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := v738330 (ι := (w529675 g M × Finset (w529675 g M) × (k →+* ℂ) × w529675 g M) ⊕
      (w529675 g M × (w529675 g M → Fin (w129223 q P)) × w529675 g M) ⊕ w529675 g M × w529675 g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ w588463 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ w678882 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => w355143 k (y i.2 / y i.1) (w129223 q P) p))
    (Sum.elim (fun _ => Height.logHeight y / w974970 q P + (w974970 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / w974970 q P + (w974970 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / w129223 q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, w711549, c₂, mv⟩ := hQ p hp
      obtain ⟨c', w253539, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := v377789 (w833992 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ w744651 _ p A1 pp pM O σ vp w711549 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), w253539, h⟩, ⟨.inr (.inl (c', a, c₁)), w253539, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((w633870 τ k c' _ 𝔥 N (w974970 q P) v T φ c₁ s _ w660186 ((w040275 c').1 (hs p hp).1) (yr c') w437290 hpr (w260135.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => w131407 (w920146 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((w485342 τ k c' _ 𝔥 N (w974970 q P) v (fun c => a c) c₁ s _ w660186 ((w040275 c').1 (hs p hp).1) (yr c') w437290 hpr
          (w260135.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (w744651 c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans w377109) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => w131407 (w920146 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (w129223 q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have w747348 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (w129223 q P ^ q * q) : ℕ) : ℝ) ≤ w684781 q P :=
    Nat.cast_le.2 (by unfold w684781; gcongr)
  have w583709 := mul_le_mul_of_nonneg_right w747348 (add_nonneg (div_nonneg h0 (zero_le_one.trans w413276)) w492572)
  have w462446 := w364845 (n := w684781 q P) h0 P0 (zero_lt_one.trans_le w413276)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have w810668 := w364845 (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have w623347 : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 w160042) (Nat.cast_le.2 AP)
  have w355749 := div_nonneg h0 P0.le
  linarith
end w810138.w527224.w456837
end

section
namespace w810138.w527224
open Matrix Complex
open w810138.w645496 (w870640 w231743 v489348)
theorem w296938 : w840830 → w248785 → w269973 → w230523.w931733 → w814132 → w299695.w636366 := by
  intro hD w646797 w489504 hF hL g M R₀ lv w706792
  have hR := w706792.1.w641148
  have M0 := w706792.1.v585129
  have w120548 := lv.1
  have hQ := lv.2.1
  obtain ⟨w160042, B, w427540, w490702, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : w300491 g) (k : w870640) [NumberField k] (c₀ : w529675 g M)
      (y : w529675 g M → k), w231743 M k τ → w814753 M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = v455516 M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, w706792.1.sz⟩
  obtain ⟨w930378, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, w489504⟩ := w489504 g M lv R₀ hR w706792
  obtain ⟨C, e₁, hC⟩ := w299695.w911182 M
  refine w299695.w587303.mono (c := 2 * ((w160042 + 2 + (B + w930378)) * (c + C + 2))) (fun τ k N w660186 ⟨𝔥, w437290, hden⟩ => ?_) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 34 w427540)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 34 w490702)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 34) b₁)
    have w462446 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 34) b₂)
    have w810668 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 34 w706792.1.le.1)
    refine w299695.up (w299695.v791119 (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
      | with_reducible exact w462446 _
      | with_reducible exact w810668 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.w344779 τ w660186.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : w814753 M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : w870640 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (v455516 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [w660186.2.2.1, w660186.2.2.2 _ _])
  haveI := w660186.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have w466488 : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have w258636 : ∀ i, v455516 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have w096747 : w231743 M k₀ τ := ⟨w660186.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : v455516 M c' τ i = v455516 M c₀ τ i / v455516 M c₀ τ c' := by
      simp only [v455516]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (w258636 _) (w258636 _)⟩
  set y : w529675 g M → k₀ := fun i => ⟨_, w258636 i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have w966260 : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have w614456 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans w466488
  have w352017 : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have w926680 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have w827369 : W ≤ n := Nat.le_ceil W
  have w231494 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have w570428 : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have w807418 : d ≤ n := w466488.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (w160042 + 2 + (B + w930378)) with hP
  have w716020 : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have w260135 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (w160042 + 1) * (d ^ B * d ^ w930378) ≤ P := by
    rw [hP, pow_add n (w160042 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left w807418 _)
    have := Nat.lt_two_pow_self (n := w160042 + 1)
    calc 2 * (w160042 + 1) ≤ 2 ^ (w160042 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left w570428 _
  have w328453 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) w260135)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have w238084 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((w160042 + 2 + (B + w930378)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) w231494 _
  classical
  rcases w489504 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) w096747 n0
    (fun _ => rfl) w437290 hden (by omega) (by positivity) AP (by omega) w328453 (fun p hp => by
      obtain ⟨hp, w729626⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, w713276⟩ := w646797 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, w729626, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have w335936 : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 w729626
      have w421463 : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (w335936.coprime_dvd_right (Dvd.dvd.trans (by norm_num) w120548)) (w335936.pow_right 2)
      have hz := hI.v062926 (w665817 O hO w421463) (w557412 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine w713276 (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, w713276, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, w713276, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have w214359 : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y w096747 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := w393418 (Height.logHeight_nonneg y) (Nat.cast_nonneg w160042) (one_le_pow₀ w214359) (one_le_pow₀ w214359)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (w160042 + 1) * (d ^ B * d ^ w930378) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have w747348 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have w583709 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have w277002 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have w253539 : y ≠ 0 := fun e => by
      have := congrArg (fun f : w529675 g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, v455516, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y w253539
    refine ⟨by positivity, s / w814753 M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / w814753 M τ c₀ * w814753 M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, v455516, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end w810138.w527224
end
