import P.M54956

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296 v145570 w377019)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)

section
variable {D : w063846} {C : D.v410370} {m n m₀ l Y : ℕ} {ζ : ℂ} {I : v167553 C m} {g : w207321} {Λ : w046264 C ζ m₀ l Y} {R : w682678 D g}
  {L : Type} [Field L] [CharZero L] (G : w892023 Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def w507285 (i : Fin m) : G.K T ξ := ⟨ξ i, IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨i, rfl⟩))⟩
def v413562 (j : Bool) (a : Λ.A) : G.K T ξ :=
  ⟨G.U j a, IntermediateField.subset_adjoin _ _ (j.rec (.inl (.inr ⟨a, rfl⟩)) (.inr ⟨a, rfl⟩))⟩
def v921748 (O : ValuationSubring L) (ι : G.K T ξ →ₐ[v436134 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem w344230 {σ σ' : L ≃ₐ[v436134 T] L} {p p' : w355979 g n m} (h : w484119 I G T ξ R (fun a => G.j (σ a)) p)
    (h' : w484119 I G T ξ R (fun a => G.j (σ' a)) p') : v163401 (G.K T ξ) σ = v163401 (G.K T ξ) σ' ↔
      p.2.2 = p'.2.2 ∧ ∀ j, Λ.U I.c₀ (R.pt j p.2.1) = Λ.U I.c₀ (R.pt j p'.2.1) := by
  refine ⟨fun e => ?_, fun e => IntermediateField.adjoin_algHom_ext (v436134 T) fun x hx => G.j.injective ?_⟩
  · have e' : ∀ x : G.K T ξ, G.j (σ x) = G.j (σ' x) := fun x => congrArg G.j (DFunLike.congr_fun e x)
    exact ⟨funext fun i => (h.2.1 i).trans ((e' (w507285 G T ξ i)).trans (h'.2.1 i).symm),
      fun j => funext fun a => (h.2.2 j a).symm.trans ((e' (v413562 G T ξ j a)).trans (h'.2.2 j a))⟩
  have := fun j a => (h.2.2 j a).trans ((congrFun (e.2 j) a).trans (h'.2.2 j a).symm)
  rcases hx with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [(h.2.1 i).symm.trans ((congrFun e.1 i).trans (h'.2.1 i)), this _ a, this _ a]

variable (I) in
theorem w253640 (O : ValuationSubring L) (σ : L ≃ₐ[v436134 T] L) (v v' : w427199 D.n (ZMod l)) :
    ((v921748 G T ξ O (v163401 _ σ)).valuation (w507285 G T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (∀ g, v667774 Λ (v413562 G T ξ) (v921748 G T ξ O (v163401 _ σ)) g ↔ v667774 Λ G.U (v132842 O σ) g) ∧
    (v747052 Λ v v' (w507285 G T ξ) (v413562 G T ξ) (v921748 G T ξ O (v163401 _ σ)) I.t ↔ v747052 Λ v v' ξ G.U (v132842 O σ) I.t) :=
  ⟨(w031609 (Λ := Λ) (m := m) (v163401 (G.K T ξ) σ : G.K T ξ →+* L) O).1 _,
    ((w031609 (algebraMap (G.K T ξ) L) (v132842 O σ)).2 (v413562 G T ξ)).imp_right fun h => h v v' (w507285 G T ξ) I.t⟩

theorem w973235 (O : ValuationSubring ℂ) {σ : L ≃ₐ[v436134 T] L} {p : w355979 g n m} (h : w484119 I G T ξ R (fun a => G.j (σ a)) p)
    (v v' : w427199 D.n (ZMod l)) :
    ((v921748 G T ξ (O.comap G.j) (v163401 _ σ)).valuation (w507285 G T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (∀ g, v667774 Λ (v413562 G T ξ) (v921748 G T ξ (O.comap G.j) (v163401 _ σ)) g ↔ v667774 Λ (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O g) ∧
    (v747052 Λ v v' (w507285 G T ξ) (v413562 G T ξ) (v921748 G T ξ (O.comap G.j) (v163401 _ σ)) I.t ↔
      v747052 Λ v v' p.2.2 (fun j => Λ.U I.c₀ (R.pt j p.2.1)) O I.t) := by
  rw [show (fun j => Λ.U I.c₀ (R.pt j p.2.1)) = _ from (funext₂ h.2.2).symm, show p.2.2 = _ from funext h.2.1]
  exact (w031609 (G.j.comp (v163401 (G.K T ξ) σ : G.K T ξ →+* L)) O).imp (· _) fun k =>
    (k (v413562 G T ξ)).imp_right fun k => k v v' (w507285 G T ξ) I.t
end

set_option maxHeartbeats 800000 in
theorem w668241 : w805224 := by
  intro w861064 w596180 w327405 w837161 w027384 w998696 w377134 w563344 w333691 w714186 w209681 w126156 w681299 w887311 D C ζ w882505 m n w596958
  classical
  obtain ⟨c1, w596180⟩ := w596180 D C ζ w882505 m n w596958
  obtain ⟨c2, w327405⟩ := w327405 D C ζ w882505 m n w596958
  obtain ⟨w915672, w861064⟩ := w861064 D c2 (Fin n)
  obtain ⟨_, w837161⟩ := w837161 D C ζ w882505 m n w596958
  obtain ⟨_, w027384⟩ := w027384 D C ζ w882505 m n w596958
  obtain ⟨_, w998696⟩ := w998696 D C ζ w882505 m n w596958
  obtain ⟨_, w377134⟩ := w377134 D C ζ w882505 m n w596958
  obtain ⟨_, w563344⟩ := w563344 D C ζ w882505 m n w596958
  refine ⟨(c1 + 1) * w915672 + 1 + (c1 + 1) + w915672, ?_⟩
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD w512847 w437290 w573381 hN
  have w468464 := hD.two
  have w857491 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, w275744, 𝒮, Γ, hC, s, hs, s1, rfl, w886459⟩ := w596180 L I T ξ x S X Z ev N hD ((w857491 (by omega)).trans w512847)
  replace hC := w050144 hC (w857491 (Nat.le_add_right c1 1))
  have w497214 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, w443008, M, hP, hG⟩ := w861064 g R (Fin m) (X ^ (c1 + 1) : ℕ) (v132272 w275744) 𝒮 Γ (by exact_mod_cast w468464.trans w497214)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) w275744, by simp [v132272]⟩ hC.w511153.1 hC.w511153.2.1 hC.w511153.2.2.2 hC.w511153.2.2.1
    (w327405 L I T ξ S X Z ev N _ w275744 g R 𝒮 Γ hD.mod w468464 w497214 hC)
  have hL := w377134 L I T ξ X _ w275744 g R 𝒮 Γ r y k β w443008 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) → I.t → w226770 I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, w959722⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := w892296 (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, w810138.w250134.v939105 ev (w959722 _) (w810138.w250134.w713358 _ w959722 Q), hD.mod.w362701, e, zero_mul]
    exact (hC.w511153.1.mem s hs).1 (by simp [w965520, v132272, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.w362701, e, w810138.w250134.v767216])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) w497214)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ w437290 w573381 hN' with w387345 | ⟨w219439, w217272, w825977, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := w387345
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨w275744, w219439, hC.nd.1, hC.nd.2.2.trans (w857491 (by omega)), w217272, (w810138.w527224.w238551 w468464 w825977).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp w900349 w916073 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s) →
      w046834 K w915672 fun γ : Γ => lam R l (w293067 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp w900349 i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp w900349 i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.w362701, a, w810138.w250134.v701206 ev (w959722 _) (w959722 _), hD.mod.w362701, hD.mod.w362701, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (w810182 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, w615437, w652802, hO, w230038⟩ := w209681 n r y hP.pos hP.ind
  have uH := w230038.1
  obtain ⟨q₀, hq₀⟩ := w887311 _ _ _ _ 𝒮 Γ hC.w511153.1 hC.w511153.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, w117176, hφ, hσ, w565575⟩ := w027384 L I T ξ _ w275744 g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ w615437
  obtain ⟨w521630, e1⟩ := hφ s hs
  have eT : (fun j => val w521630 (T j)) = fun j => val ev (T j) := funext fun j =>
    (w892296 (fun j => val w521630 (T j)) j).symm.trans (by rw [← e1.1, s1, w892296])
  haveI := (w837161 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod w468464 ok).2.1
  have w628036 : w810138.w250134.Over (w059768 T) (MvPolynomial.X 0) (w652802.comap G.j) := fun x => by
    have e : G.j (w059768 T x) = w059768 (fun i => w617739 r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (w059768 T) = w059768 fun i => w617739 r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun w117176.1 (finSuccEquiv n i)
        rw [w892296] at this
        simpa [w059768] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(w031609 (Λ := Λ) (m := m) G.j w652802).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (w617739 r y u₀, w468274 γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.w511153.1.w050415 _ γ.2 _ ((hP.w059037 i).2 u₀ uH)
  choose σ σa w357966 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), w468274 (x * a).1 (β i u₀) = w468274 x.1 (w468274 a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((v783488.w345179 g _).2 a.1 (w131378 hC ((hP.w059037 i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), v163401 (G.K T ξ) (σ i a) = v163401 (G.K T ξ) (σ i' b) →
      v163401 (G.K T ξ) (σ i (x * a)) = v163401 (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (w951645 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (w951645 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have w969852 : ∀ i (a : Γ), ∀ h ∈ H, v163401 (G.K T ξ) (σ i (h * a)) = v163401 (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [w344230 G T ξ (w357966 _ _) (w357966 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (w951645 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
    ∃ σ : L ≃ₐ[v436134 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 _ σ
  have hI' : (⋃ i, Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := w565575 s' h1
      obtain rfl : w617739 r y u₀ = w := w117176.1.trans (by simpa only [w810138.w250134.w521144] using up.1.symm)
      obtain ⟨β', w747348, rfl⟩ := hP.w668957 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' w747348
      exact ⟨i, ⟨γ, hγ⟩, (w344230 G T ξ (w357966 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨w459039, w367924⟩ := w333691 n L T hb (G.K T ξ) _ I₀ w628036 hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (w357966 i 1).2.1 I.z
    rw [this]; simpa using x0
  have w829096 : ∀ i, w652802.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ w383030 (fun u => (β i u).2 I.z) s := fun i h => by
    have w465623 := (hL i).1
    obtain ⟨s, -, h2⟩ := w714186 _ r y _ w465623 ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (w230038.2.2 _ _ _ _ (w377019 r y).1 w465623 (w377019 r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have w473494 := fun i (γ : Γ) v' (h : w652802.valuation ((β i u₀).2 I.z) < 1) =>
    w563344 L I T ξ _ w275744 g R 𝒮 Γ r y (β i) (w443008 i) (M i) γ (κ i) u₀ w652802 m₀ l Y Λ (w293067 l v) v' hC (hP.w059037 i) w230038 lp
      (hP.w443008 i).2.2 (hP.w317477 i false) (hκ i (w829096 i h))
  refine ⟨G, w521630, w652802.comap G.j, { hD with mod := { hD.mod with
      w362701 := fun i => by rw [← e1.2.1 i, w886459]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    w998696 L I T ξ _ S X Z ev N _ w275744 g R 𝒮 Γ m₀ l Y Λ G hD hC w916073 ok, w628036, fun w344057 s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := w459039 (v163401 _ s')
    have e : v921748 G T ξ (w652802.comap G.j) (v163401 _ s') = v921748 G T ξ (w652802.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := w253640 I G T ξ (w652802.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := w973235 G T ξ w652802 (w357966 i γ) 1 1
    rw [e] at a
    exact ((w473494 i γ 1 (b.1.1 (a.1.2 h))).1 w344057).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := v145570 fun ι : G.K T ξ →ₐ[v436134 T] L =>
      (v921748 G T ξ (w652802.comap G.j) ι).valuation (w507285 G T ξ I.z) < 1 ∧
        v747052 Λ (w293067 l v) v' (w507285 G T ξ) (v413562 G T ξ) (v921748 G T ξ (w652802.comap G.j) ι) I.t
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
        · exact w126156 Γ _ (fun γ => v163401 (G.K T ξ) (σ i γ)) (fun γ => lam R l (w293067 l v) v' (κ i) (M i) γ I.t) B K w915672 H (eqv i i)
            (w969852 i) (fun a ha => (w473494 i a v' h).2
            ((w973235 G T ξ w652802 (w357966 i a) (w293067 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (w829096 i h))
        · have : ((B : Set _) ∩ Set.range fun γ => v163401 (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((w973235 G T ξ w652802 (w357966 i a) (w293067 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := w253640 I G T ξ (w652802.comap G.j) s' (w293067 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩

end w581521.H.E
