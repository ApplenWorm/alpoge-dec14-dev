import P.M07759
import P.M63826
import P.M82823
import P.M68205
import P.M31918
import P.M59711
set_option autoImplicit false
noncomputable section

section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem w488658 (w266215 : w468798.w490032) (w222759 : w363719) (w887311 : w468798.w106873) : w347178 → w867174 → w192008 → w284500 → w578065 → w357213 → w360912 → w810138.w527224.w964849 → w810138.w527224.w840114 → w810138.w527224.w547983 →
  w810138.w527224.w947552 → w810138.w527224.w837773 → w634937 := by
  intro w861064 w621336 w998696 w027384 w377134 w563344 hA w333691 w714186 w209681 w126156 w681299 g r M m n lw R₀ hB₀ hg₀ hr₀ w140021 hm₀ hn₀ w596180
  classical
  have M0 := w651982 lw
  obtain ⟨C', c1, w395962, w681761, w596180⟩ := w596180 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨w915672, w249824, w861064⟩ := w861064 g r M c1 (Fin n) _ (hB₀.E 10) (w299695.w718892 10 hg₀) (w299695.w718892 10 hr₀) (w299695.w718892 10 w140021) w681761
    (w299695.w718892 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [w299695.w579519] at w249824 w861064
  obtain ⟨cH, w621336⟩ := w621336 g r M m n lw
  refine ⟨C', (c1 + 1) * w915672 + 1 + (c1 + 1) + M + w915672 + 1, w395962, (by refine w299695.up (w299695.v791119 (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun X => ?_⟩
  by_cases w468464 : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (w468464 hD.two).elim⟩
  have w857491 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have w497214 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, w355865, w861064⟩ := w861064 (X ^ (c1 + 1)) (w468464.trans w497214)
  refine ⟨B₀, w056784.R.shift (c := c1 + 1) (hB₀.E 54) (w299695.w848451 (by norm_num) _) (by refine w299695.up (w299695.v791119 (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
    Nat.lt_two_pow_self.le w355865, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD w552858 w512847 hu hrk => ?_⟩
  clear w355865 w395962 w681761 w249824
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
end
section
namespace w228282.w642562.K
open Matrix Complex w810138 w810138.w527224.w456837 MvPolynomial
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224.I (w791833)
variable {g r M m : ℕ}
theorem w983445 (h : w810138.w527224.w731722) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (w140021 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : w611616 g r M m) t, v827334 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, w232015, H⟩ := h m R₀ hB₀ hm₀
  have w887801 := w056784.R.w286677 hB₀ hg₀ hr₀ w140021
  obtain ⟨c', w461579, hc⟩ := w299695.w086616.ex <| ((w299695.w086616.v011996.add (w299695.w086616.const (Fintype.card (w247873 g r M) + 1))).pow c)
  refine ⟨c', (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [w461579]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h w838305 w512847 => ?_⟩
  obtain ⟨Y, w223984, w501625⟩ : ∃ Y, Y = X + (Fintype.card (w247873 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X w838305).trans w512847⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, w418758 f D B → w418758 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) w501625 _ (((p.mono d le_rfl).v121055 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := w418758.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (w791833 T I.u)) w418758.v122109 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (w791833 T I.u')) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).v121055 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).v121055 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨w087246, w105579, w358612, h1, h2, h3, h4, q⟩
    refine ⟨w087246, w105579, w358612, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (w418758.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := w358612 c
      have := w358612 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem w955179 (n c2 w915672 w383179 w550517 R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : w915672 ≤ R₀) (w758661 : w383179 ≤ R₀)
    (b₆ : w550517 ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ w188252 n c2 X ^ w550517 → N ≤ (X + l) ^ w915672 →
    w983202 n c2 w383179 X l ((X + l) ^ w915672) N ≤ X ^ c := by
  have hR : w299695.w086616 _ (w971688 n) := ((w299695.w086616.const _).mul w299695.w086616.v011996).mul w299695.w086616.v011996
  have hK : w299695.w086616 _ (w763547 n c2) := ((w299695.w086616.v011996.pow c2).mul (hR.mul (((w299695.w086616.const (n + 4)).add
    (((w299695.w086616.v011996.pow c2).add (w299695.w086616.const 1)).mul hR)).pow n))).add (w299695.w086616.const 1)
  have hY : w299695.w086616 _ (w188252 n c2) := (((w299695.w086616.v011996.add hK).pow c2).add (w299695.w086616.v011996.pow c2)).add w299695.w086616.v011996
  have hl : w299695.w086616 _ fun X => w188252 n c2 X ^ w550517 := hY.pow w550517
  have hW := (w299695.w086616.v011996.add hl).pow w915672
  obtain ⟨w333408, w281631, hW⟩ : ∃ c, c ≤ w299695.E 1 R₀ ∧ w299695.w086616 c fun X => (X + w188252 n c2 X ^ w550517) ^ w915672 := by
    refine ⟨_, ?_, hW⟩
    exact (by refine w299695.up (w299695.v791119 (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (w299695.w086616.const 2)).pow w383179
  have hD := (w299695.w086616.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, w461579, hc⟩ := w299695.w086616.ex <| (((hW.mul hD).add (hW.mul (hE.add (w299695.w086616.const 1)))).add
    (((hE.add (w299695.w086616.v011996.mul hD)).add ((w299695.w086616.const 2).mul w299695.w086616.v011996)).add hl)).add (w299695.w086616.v011996.pow c2)
  refine ⟨c, (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [w461579]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ w915672 ≤ (X + w188252 n c2 X ^ w550517) ^ w915672 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ w915672 = W at h4
  unfold w983202 w864189
  beta_reduce
  gcongr
theorem w003531 (w611673 : w250134.w383571) (hST : w250134.w907405) (w833823 : w634937) (hH : w566166) (w544482 : w167719) (w199738 : w810138.w527224.w642110) (w069827 : w810138.w527224.w026662)
    (w323232 : w404009) (hW : w930260) (hP : w810138.w527224.w781503) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : w299695.w524132 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (w140021 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (w156860 : w293906 g r M R₀) :
    ∃ C c : ℕ, C ≤ w299695.E 10 R₀ ∧ c ≤ w299695.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ w299695.E 22 (w299695.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : w611616 g r M m) (c₀ : w529675 g M) (t : w642718 g r M)
    (T₁ T₂ : w300491 (g + r)) (𝔲 : Sub r) (k : w870640) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ), w063846 I C t (fun i => y i) X Z T ξ ev N → w588642 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → w886607 𝔲 → Module.finrank ℚ (w902915 𝔲 T₁) = Module.finrank ℚ (w902915 𝔲 T₂) → v426013 𝔲 (X ^ c) B T₁ T₂ t ∨
    w654877 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → w902096 (l ^ n) (v549765 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (w204465 (l ^ n) c₀ T₁)
          (w204465 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, w395962, w167458, w833823⟩ := w833823 g r M m n lv R₀ hB₀ hg₀ hr₀ w140021 hm₀ hn₀ w156860
  obtain ⟨w915672, w249824, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ w140021 hm₀ hn₀
  obtain ⟨w383179, w104970, w611673⟩ := w611673 n R₀ hB₀ hn₀
  obtain ⟨w550517, w688314, hP⟩ := hP R₀ hB₀
  obtain ⟨c, w232015, hc⟩ := w955179 n c2 w915672 w383179 w550517 _ (hB₀.E 54) (w299695.w718892 54 hn₀) w167458 (w299695.up w249824) (w299695.up w104970) (w299695.up w688314)
  rw [w299695.w579519] at w232015
  refine ⟨C, c, w395962, w232015, fun X => ?_⟩
  obtain ⟨B₀, w355865, w833823⟩ := w833823 X
  refine ⟨B₀, w355865, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat w512847 MX w419095 rk => ?_⟩
  clear w355865 w395962 w232015 w167458 w249824 w104970 w688314
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (w763547 n c2 X) hd hat (w009678.trans w512847) w419095 rk with h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w404916 h (by exact_mod_cast w009678) le_rfl)
  right
  obtain ⟨l, lp, w545725, w369714, w900349⟩ := hP (w188252 n c2 X) w219439 (w468464.trans (Nat.le_add_left _ _)) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have w117843 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) w545725
  obtain ⟨n₀, e, G, w521630, O, B, n0, hd', ok, hto, hU, sep, w628036, hBc, sat, hB⟩ := hl l lp w900349
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) w545725)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ w521630 N G l hd' odd ok
  obtain ⟨-, -, w501930, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ w521630 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X w468464 l _ w369714 hN
  have w314287 : 0 < Module.finrank (v436134 T) (G.K l T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + l) ^ w915672 := pow_pos (by omega) _
  have w548497 : X ^ w915672 ≤ (X + l) ^ w915672 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis κ x ((X + l) ^ w915672) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono w548497 (pow_le_pow_right₀ one_le_two w548497)) w513829 w485398 sep w628036 sat
    (w514484 w314287 w492572 hBc)
  have w795580 : w250134.v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K l T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K l T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + l) ^ w915672 = W at hF w492572 hψ w240374
  have w121947 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have w717726 : N₁ * W * w971688 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold w971688; ring
  rw [w121947] at hψ
  change w357067 T (ψ : L) _ (2 ^ w864189 n w383179 X W N₁) at hψ
  rw [w717726] at w240374
  unfold w983202 at hF
  have w109557 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ w240374 w109557
  generalize w864189 n w383179 X W N₁ = E at hF hψ
  have x0 : val w521630 (ψ : L) ≠ 0 := fun e => w155750 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ w521630 ψ D E N₁ Z hd'.mod.indep hψ w795580 (by omega) (by omega) e))
  have z0 : val w521630 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((w418758.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have w971503 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w069827 m _ L _ X Z T ξ w521630 N ψ D _ hd'.mod w971503 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have w141454 : 0 < X * D := Nat.mul_pos (by omega) w109557
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine w322135 (w359202 hW ((hW k).2.1 _ p0) (w323232 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) (Nat.mul_pos w141454 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro w848696 ⟨w961203, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← w559312, e, w559312, map_natCast] at this
    have w641026 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ w961203 i)
    refine w199738 m n L _ X Z T ξ w521630 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 w628036
      (u N ((Dvd.intro_left _ rfl).mul_right _)) w641026 fun σ h1 h2 => ?_
    exact w240374 _ ((hB σ h1).2 (w544482 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ w521630 N (l ^ n₀) _ G _ O' (w810138.w527224.v132842 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) w641026
      (hM O' e l n₀ lp w117843 n0 (u l (Dvd.intro_left _ rfl))) (w475558 w628036 σ) ((w559312 _ O _).2 h1) h2 (hB σ h1).1))
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 w141454
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := w997000 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have w624511 := w816603 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have w886459 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem w047167 : w250134.w770768 → w250134.w383571 → w250134.w907405 → w810138.w527224.w731722 → w634937 → w566166 → w167719 → w810138.w527224.w642110 → w810138.w527224.w026662 → w404009 → w930260 →
  w810138.w527224.w781503 → w002197 := by
  intro h2 w611673 hST w443249 w833823 hH w544482 w199738 w069827 w323232 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ w140021 hm₀ w156860
  obtain ⟨c1, w681761, hR⟩ := w983445 w443249 g r M m R₀ hB₀ hg₀ hr₀ w140021 hm₀
  obtain ⟨C, w821773, w395962, w083373⟩ : ∃ C, c1 ≤ C ∧ C ≤ w299695.E 56 R₀ ∧ w299695.E 56 R₀ ≤ C := ⟨_, w299695.up w681761, le_rfl, le_rfl⟩
  obtain ⟨C', w914925, h2⟩ := h2 m C _ (hB₀.E 56) (w299695.w718892 56 hm₀) w395962
  rw [w299695.w579519] at w914925
  obtain ⟨c, w461579, hc⟩ := w299695.w086616.ex <| (((w299695.w086616.v011996.add (w299695.w086616.const M)).add (w299695.w086616.const (2 * (g + r)))).pow C').pow (C + 1)
  have w232015 : c ≤ w299695.E 66 R₀ := (by refine w299695.up (w299695.v791119 (k := 61) hB₀ ?_) (by norm_num); rw [w461579]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  clear w461579
  refine ⟨w299695.E 10 R₀, c, w299695.w848451 (by norm_num) _, w232015, fun P w260135 => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz w419095 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P w260135
  have h0 := w552000 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    refine .inr (w322135 ((hW k).2.1 _ w979360) (fun O ⟨w961203, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w250134.w713358 O w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := w816603 (a := P ^ c) w979360 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have w468464 : 2 ≤ X := by omega
  obtain ⟨w915899, cn, w014517, w788316, w621878⟩ := w003531 w611673 hST w833823 hH w544482 w199738 w069827 w323232 hW hP g r M m n lv (w651982 lv) R₀ hB₀ hg₀ hr₀ w140021 hm₀
    (nm.le.trans hm₀) w156860
  obtain ⟨w732326, w611855, w621878⟩ := w621878 X
  have hC := w788316.trans w083373
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left w763171 _)).trans hc
  rcases w621878 L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨w468464, mod, w157548, hR _ L _ _ X _ T ξ ev N' I t mod w468464 (up _ w821773)
    (w584219 (algebraMap k ℂ) his w014517 (by omega)), z0⟩ hat
    (up _ hC) (by omega) w419095 rk with h | h
  · exact .inl (w404916 h top (w299695.up (w056784.R.shift (hB₀.E 66) (w299695.w848451 (by norm_num) _) w232015
      ((w763171.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) w611855)))
  · exact .inr (w322135 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt w390683 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end w228282.w642562.K
end
