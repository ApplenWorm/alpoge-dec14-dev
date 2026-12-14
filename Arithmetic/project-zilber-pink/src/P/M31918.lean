import P.M55184
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}

theorem w259633 (hA : w360912) (lw : Lw g M) {c₀ : w529675 g M} {γ : w467740 (g + r)} (hγ : v568754 M γ) {l : ℕ} (hl : 0 < l)
    {T T' : w300491 (g + r)} (h : T ∈ w982834 g r) (h0 : w228282.co M T (none, c₀) ≠ 0) (h' : T' ∈ w982834 g r)
    (w918091 : w228282.co M T' (none, c₀) ≠ 0) (e : ∀ a, w720778 l a → w204465 l c₀ T a = w204465 l c₀ T' a) (b : v574918 (g + r)) (hb : w720778 l b) :
    w204465 l c₀ (v089970 γ.1 T) b = w204465 l c₀ (v089970 γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' w918091 l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((w934496 hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : w611616 g r M m} {c₀ : w529675 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {w275744 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (w467740 (w354531 g r))}
  {ρ : Bool → Γ →* w467740 (g + r)} {G : w892023 g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → v996760 (w354531 g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[v436134 T] 𝕃}
theorem w963873 (w266215 : w468798.w490032) (w222759 : w363719) (hA : w360912) (w126156 : w810138.w527224.w947552) (w681299 : w810138.w527224.w837773) (lw : Lw g M)
    (C : w351293 I c₀ T ξ c Y w275744 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (v436134 T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (w161593 : ∀ i γ, w503246 G c₀ ξ l (σ i γ) (w468274 γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[v436134 T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, w046834 K c' fun γ => v163401 (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => v163401 (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => v163401 (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := w651982 lw
  have mem : ∀ i (γ : Γ), (w, w468274 γ.1 (q i)) ∈ 𝒮 := fun i γ => C.w321856.w511153.w050415 _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, w210497 j (w468274 (x * a).1 (q i)).1 = v089970 (ρ j x).1 (w210497 j (w468274 a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : v996760 (w354531 g r) (Fin m) => w210497 j y.1) (w014189 w266215 C x a (hq i))).trans (w023782 w266215 w222759 C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), v163401 (G.K l T ξ) (σ i a) = v163401 (G.K l T ξ) (σ i' b) →
      v163401 (G.K l T ξ) (σ i (x * a)) = v163401 (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [w768150 (w161593 _ _) (w161593 _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact w259633 hA lw (C.st j x) hl (w418002 C j (mem i a)).1 (w418002 C j (mem i a)).2.1 (w418002 C j (mem i' b)).1
      (w418002 C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, w478572⟩ := w810138.w527224.w871586 ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine w681299 _ k K c' (fun i => Set.range fun γ => v163401 (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    w126156 Γ _ (fun γ => v163401 (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (w768150 (w161593 _ _) (w161593 _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (w549791 C j h)
    rw [mul]
    exact congrFun ((a1 _ (w418002 C j (mem i a)).1 (w418002 C j (mem i a)).2.1 l hl).2 (w478572 h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem w278258 (w266215 : w468798.w490032) (w222759 : w363719) (w887311 : w468798.w106873) : w655209 := by
  intro w861064 w596180 w621336 w998696 w027384 w377134 w563344 hA w333691 w714186 w209681 w126156 w681299 g r M m n lw
  classical
  have M0 := w651982 lw
  obtain ⟨C', c1, w596180⟩ := w596180 g r M m n lw
  obtain ⟨w915672, w861064⟩ := w861064 g r M c1 (Fin n)
  obtain ⟨cH, w621336⟩ := w621336 g r M m n lw
  refine ⟨C', (c1 + 1) * w915672 + 1 + (c1 + 1) + M + w915672 + 1, fun X => ?_⟩
  by_cases w468464 : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (w468464 hD.two).elim⟩
  have w857491 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have w497214 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, w861064⟩ := w861064 (X ^ (c1 + 1)) (w468464.trans w497214)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD w552858 w512847 hu hrk => ?_⟩
  obtain ⟨w275744, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, w886459⟩ :=
    w596180 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD w552858 ((w857491 (by omega)).trans w512847)
  replace hC := w856629 hC (w857491 (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, w443008, R, hP, hG⟩ := w861064 (Fin m) (v132272 w275744) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) w275744, by simp [v132272]⟩ hC.w321856
  have hL := w377134 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ w275744 𝒮 Γ ρ s₀ y k β w443008 R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ w383030 (fun u => (β i u).2 I.z) q) → w931005 ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ w383030 (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨w219439, w217272, w825977, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (w404916 ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have w903079 : w275744.totalDegree ≤ X ^ (c1 + 1) := (w313964 hC.nd).trans (by exact_mod_cast hC.w321856.size.1)
  refine .inr ⟨w275744, w219439, hC.nd, w903079.trans (w857491 (by omega)), w217272, (w810138.w527224.w238551 w468464 w825977).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp w900349 w688841 => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp w900349
  have w805183 : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (w857491 (Nat.le_add_right M (c1 + 1)))
    have b := w857491 (Nat.le_add_left (c1 + 1) M)
    have d := w857491 (show M + (c1 + 1) + 1 ≤ (c1 + 1) * w915672 + 1 + (c1 + 1) + M + w915672 + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have w856118 : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have w744651 : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, w615437, w652802, w430579, w230038⟩ := w209681 n s₀ y hP.pos hP.ind
  have uH := w230038.1
  obtain ⟨q₀, hq₀⟩ := w887311 _ _ _ _ 𝒮 Γ hC.w321856.w511153 hC.w321856.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, w117176, w217862⟩ := w027384 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ w275744 𝒮 Γ ρ hD hC _ hq₀ w615437
  obtain ⟨hφ, hσ, hst⟩ := w217862 _ w856118 (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨w521630, e1⟩ := hφ s hs
  have eT : (fun j => val w521630 (T j)) = fun j => val ev (T j) := funext fun j =>
    (w892296 (fun j => val w521630 (T j)) j).symm.trans (by rw [← e1.1, s1, w892296])
  obtain ⟨-, iU, fL, -, sub, -⟩ := w621336 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD w856118 ok
  obtain ⟨-, -, fl, -⟩ := w621336 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have w628036 : w250134.Over (w059768 T) (MvPolynomial.X 0) (w652802.comap G.j) := fun x => by
    have e : G.j (w059768 T x) = w059768 (fun i => w617739 s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (w059768 T) = w059768 fun i => w617739 s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun w117176 (finSuccEquiv n i)
        rw [w892296] at this
        simpa [w059768] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (w430579 x).1), ?_⟩
    rw [← (w430579 x).2, ← e]
    exact (w172774 (RingHom.id 𝕃) G.j (O := w652802.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (w617739 s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.w059037 i).2 u₀ uH
  choose σ σa w357966 using fun i (γ : Γ) => hσ _ (hC.w321856.w511153.w050415 _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[v436134 T] 𝕃} {q}, w503246 G c₀ ξ (l ^ n₀) s' q → w503246 G c₀ ξ l s' q := fun h =>
    w705740 (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have w479769 : ∀ i γ, w503246 G c₀ ξ (l ^ n₀) (σ i γ) (w468274 γ.1 (β i u₀)) := fun i γ => w684680 w744651 (w357966 i γ)
  have w059429 : ∀ s' : 𝕃 ≃ₐ[v436134 T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, w503246 G c₀ ξ (l ^ n₀) s' (w468274 γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : w617739 s₀ y u₀ = w := w117176.trans (by simpa only [w250134.w521144] using up.1.symm)
    obtain ⟨β', w747348, rfl⟩ := hP.w668957 u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' w747348
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ w684680 w744651 up⟩
  have w059037 : ∀ i, w652802.valuation ((β i u₀).2 I.z) < 1 → w931005 ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have w465623 := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := w714186 _ s₀ y _ w465623 ⟨u₀, uH, fun e => w825271 hC (hq i) (by
      rw [(w764637 hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (w230038.2.2 _ _ _ _ (w810138.w527224.w377019 s₀ y).1 w465623 (w810138.w527224.w377019 s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have w473494 := fun i (γ : Γ) n₁ 𝓗 (h : w652802.valuation ((β i u₀).2 I.z) < 1) =>
    w563344 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ w275744 𝒮 Γ ρ s₀ y k β w443008 R i γ (κ i) u₀ w652802 l n₁ 𝓗 hD hC hP w230038 h
      (w059037 i h) lp w805183
  have w461602 := fun i γ => w473494 i γ 1
  simp only [pow_one] at w461602
  let 𝓗 : Fin k → v460876 (g + r) ℤ → Prop := fun i a => w652802.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', w249114 l t.isLeft a
    (w691979 ρ (κ i) (R i) γ' t) ∧ v549765 (l ^ n₀) 𝔲 (w210497 false s.2.1) (w210497 true s.2.1) t (w691979 ρ (κ i) (R i) γ' t)
  have w772416 : ∀ i a b, w249114 l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', w196882 h h2, h3⟩
  choose 𝓑 w667559 using fun i => w810138.w527224.v145570 fun ι : G.K l T ξ →ₐ[v436134 T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[v436134 T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ w652802.comap G.j ↔ ι a ∈ w652802.comap G.j) ∧ (w652802.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      v747052 l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (w810138.w527224.v132842 (w652802.comap G.j) s') t
  have sat : ∀ i, v795985 (w652802.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (w667559 i ι).1 h
    exact (w667559 i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := w810138.w527224.v145570 fun ι : G.K l T ξ →ₐ[v436134 T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 _ σ
  have hI' : (⋃ i, Set.range fun γ => v163401 (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := w059429 s' h1
      exact ⟨i, γ, (w768150 (down (w479769 i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have w361913 : ∀ i, (𝓑 i).card * K ≤ w915672 * Module.finrank (v436134 T) (G.K l T ξ) := fun i => by
    have w163393 : ∀ i' γ, v163401 (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (w691979 ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (w667559 i _).1 h
      have b := w068535 hA lw I (down (w479769 i' γ)) a1
      exact (w461602 i' γ _ (b.1.1 a2) (w772416 i)).1 ((b.2 _ _).1 a3)
    have u := w963873 (K := K) (c' := w915672) w266215 w222759 hA w126156 w681299 lw hC lp.pos hq (fun i γ => down (w479769 i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, v163401 (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := w163393 i' a ha
        refine w056786 (hF i (w059037 i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', w583709, w462446⟩ := w163393 i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := w630028 ρ t (γ * a⁻¹)
        have := w426000 a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', w196882 (w910106 this) w583709, w462446⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (w333691 n 𝕃 T hb (G.K l T ξ) _ I₀ w628036 hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (v436134 T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ w915672 * I₀.card * Module.finrank (v436134 T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, w521630, w652802.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      w362701 := fun i => by rw [← e1.2.1 i, w886459]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    w998696 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ w275744 𝒮 Γ ρ G l hD hC lo ok, w628036, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨w239502 p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      w239502 p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => w361913 i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact w857491 (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := w810138.w527224.v145570 fun ι : G.K (l ^ n₀) T ξ →ₐ[v436134 T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[v436134 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = v163401 _ σ
    obtain ⟨ι, h1, h2⟩ := (w333691 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ w628036 hI₁).1 (v163401 _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := w059429 s₁ h3
    have b := w068535 hA lw I v h2
    have b' := w068535 (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun w344057 => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (w667559 i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((w461602 i γ _ ac (w772416 i)).2 ⟨ac, γ, w235943, (w473494 i γ n₀ _ ac w863105).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((w473494 i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 w344057
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end w228282.w642562.w172155
