module
public import P.M37235
public import P.M26613
public import P.M45519
public import P.M57073
public import P.M88644
public import P.M78351
public import P.M69894
public import P.M86462
public import P.M19450
public import P.M84247
public import P.M08889
public import P.M68954
public import P.M25773
public import P.M38237
public import P.M53964
public import P.M88884
public import P.M38682
public import P.M09703
public import P.M10621
public import P.M02327
public import P.M42725
public import P.M48269
public import P.M29700

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open NumberField Height Module MvPolynomial w439130.V.w618655 w842550
theorem w104209 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (w : ι → A)
    (q : MvPolynomial ι ℤ) : f (aeval w q) = aeval (f ∘ w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w722959 {G : ℕ → ℕ} (hG : v074912.v801307 G) (E : w198150) {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (q : MvPolynomial ι ℤ) (hq : v992012 g q) : w854558 (G g) E.y (aeval w q) :=
  (hG E g ι).1 w _ hw ⟨q, 1, hq, v074912.w323727.w002415.mono (Nat.zero_le g), by simp, by simp⟩

theorem w825370 {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) : w309589 E t fun i => φ ⟨t i, ht i⟩ := by
  intro q hq
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

theorem w649717 {K τ : Type} [CommRing K] {g : ℕ} (y : τ → K) {c : K}
    (h : w536890 g fun _ : Unit => c) : w854558 g y c := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨rename (fun _ => none) H, fun h1 => h0 (rename_injective _ (fun _ _ _ => rfl) (by rw [h1, map_zero])),
    hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

theorem w790905 {y f r1 c1 s S₁ f₁ c2 D₁ w915672 L w905775 : ℝ} (hy : y ≤ f * (r1 * (c1 * (1 + s)))) (w029106 : 0 ≤ f)
    (hf : f ≤ w905775) (hr1 : 0 ≤ r1) (hc1 : 0 ≤ c1) (hs0 : 0 ≤ s) (hs : s * f₁ ≤ S₁) (hf₁ : 1 ≤ f₁)
    (hS₁ : S₁ ≤ c2 * (1 + D₁)) (w009678 : 0 ≤ c2) (w731726 : D₁ ≤ w915672 * L) (hL : 1 ≤ L) :
    y ≤ w905775 * (r1 * (c1 * (1 + c2 * (1 + w915672)))) * L := by
  have h1 : s ≤ c2 * (1 + w915672) * L := by
    have w827350 : s ≤ s * f₁ := le_mul_of_one_le_right hs0 hf₁
    have h2 : c2 * (1 + D₁) ≤ c2 * (1 + w915672 * L) := mul_le_mul_of_nonneg_left (by linarith) w009678
    have h3 : c2 * (1 + w915672 * L) ≤ c2 * (1 + w915672) * L := by nlinarith
    linarith
  have h4 : 1 + s ≤ (1 + c2 * (1 + w915672)) * L := by nlinarith
  have h5 : f * (r1 * (c1 * (1 + s))) ≤ w905775 * (r1 * (c1 * ((1 + c2 * (1 + w915672)) * L))) := by
    have w911673 : 0 ≤ r1 * (c1 * (1 + s)) := by positivity
    calc f * (r1 * (c1 * (1 + s))) ≤ w905775 * (r1 * (c1 * (1 + s))) := mul_le_mul_of_nonneg_right hf w911673
      _ ≤ w905775 * (r1 * (c1 * ((1 + c2 * (1 + w915672)) * L))) := by
        have w148024 : 0 ≤ w905775 := w029106.trans hf
        gcongr
  calc y ≤ _ := hy.trans h5
    _ = w905775 * (r1 * (c1 * (1 + c2 * (1 + w915672)))) * L := by ring

set_option maxHeartbeats 1000000 in
theorem w790488 {G G' G'' : ℕ → ℕ} (w513829 : v383889 1 G G') (hJ' : v383889 1 G' G'') (hT : v483322 G)
    (w932139 : w301977 G G') (w707638 : w403482 G) (w247499 : w116109 G) (hFE : w283396 G)
    (w253493 : w903042 G) (w378007 : w398376 G) (w602375 : w635549 G) (w569163 : w952844 G)
    (w001722 : w068261 G) (S : w192698) {g : ℕ} {θ : S.k} (hS : S.w534570 g θ) (hΛ : ∀ b, S.ω.Λ b = ∅)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.v079265 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : v178736 σ)
    (w619246 : ∀ i, v686540 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (P : S.G.v294081 S.E) (n : ℕ) (z : Fin (S.r + 1) → F)
    (w365465 : P.w662836 σ) (hn : n ≠ 0) (hz : (n • P).v753664 fun l => algebraMap F S.E (z l)) :
    ∃ (H : AddSubgroup (S.G.v294081 S.E)) (Q : S.G.v294081 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.w635951 (G'' (g + finrank ℚ F)) H ∧ Q.v753664 (fun l => (y l : S.E)) ∧
        P - Q ∈ H ∧ (∀ b ∈ H, (Q + b).w662836 σ) ∧ finrank F F' ≤ G'' (g + finrank ℚ F) ∧
        logHeight y ≤ G'' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : w767388 G := w513829.1
  obtain ⟨hlt, -, -, w453135, hsum, -⟩ := w174552 G hG
  set d := finrank ℚ F with w257869
  obtain ⟨o, x, hx, hPx⟩ := w473788.v294081.w940428 S.homogeneous P
  have w689345 : ∀ i, aeval x (σ i) = 0 := (hPx.w660725 hσ).1 w365465
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, w787230, hξ, w780738, hbasis, w337828, hspec, w132038⟩ :=
    w438013 hG w932139 S hS w619246 hx w689345 (Nat.le_add_right g d)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨w101355, w755951⟩ : ∃ w101355 : S.G.v294081 Ω, w101355.v753664 ξ :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.w470033 m w101355 o ξ T := ⟨hξ, w755951, hbasis.1, w337828⟩
  have w898539 : S.w534570 m θ := hS.mono ((Nat.le_add_right g d).trans hgm)
  have w571671 : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j hij => w453135 i j m m hij le_rfl
  have w417284 : m ≤ G m := (hlt m).le
  obtain ⟨K₀, w674330, w399631, w514551, w532452, Z, w737203, w183258, T₀, w512847, w336062⟩ := w707638 S m θ w898539 K o₁ ζ hgen
  have w914168 : S.v214945 (G m) θ := ⟨w898539.mono w417284, hΛ, K₀, w674330, w399631, w514551, w532452, Z, w737203, w183258, T₀, w512847, w336062⟩
  obtain ⟨Ψ⟩ := hFE S m θ w898539 Ω w101355 o ξ T hSP hbasis
  let F₀ : IntermediateField S.k S.E := (IsScalarTower.toAlgHom S.k F S.E).fieldRange
  have : Module.Finite S.k F := Module.Finite.of_restrictScalars_finite ℚ S.k F
  have w422241 : finrank S.k F₀ = finrank S.k F := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom S.k F S.E)).toLinearEquiv.finrank_eq.symm
  have : FiniteDimensional S.k F₀ := Module.finite_of_finrank_pos (by rw [w422241]; exact Module.finrank_pos)
  have hF₀ : finrank S.k F₀ ≤ G m := by
    rw [w422241]
    have h1 : finrank S.k F ≤ d := by
      rw [w257869, ← Module.finrank_mul_finrank ℚ S.k F]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
    exact h1.trans ((Nat.le_add_left d g).trans (hgm.trans w417284))
  obtain ⟨V, R, hV, w366763, w221876, w551013, w549875⟩ := w253493 S (G m) θ w914168 Ω w101355 o ξ T Ψ F₀ inferInstance hF₀
  have w272041 : ∀ e, e ≤ G^[50] m → w206673 e ξ T x := fun e he => w645572 hspec hbasis.1 fun H hH hW => by
    have h := w132038 (rename some H) ((hH.rename _).mono he) (by rw [aeval_rename]; exact hW)
    rwa [aeval_rename] at h
  have hfix : ∀ τ ∈ F₀.fixingSubgroup, S.v089970 τ (n • P) = n • P := by
    intro τ hτ
    have h := w161779 S τ hz
    have e : (fun l => τ (algebraMap F S.E (z l))) = fun l => algebraMap F S.E (z l) :=
      funext fun l => (mem_fixingSubgroup_iff _).1 hτ _ ⟨z l, rfl⟩
    rw [e] at h
    exact h.ext hz
  have w586463 : ∀ τ ∈ F₀.fixingSubgroup, (∀ t ∈ V, τ t = t) → R • (S.v089970 τ P - P) ∈ Ψ.H :=
    w549875 P x n hPx (w272041 _ (w571671 2 50 (by norm_num))) hn hfix
  have w304552 : m ≤ G^[2] m := w571671 0 2 (by norm_num)
  obtain ⟨o', w005195, T', w784143, w198582, w824554⟩ := w451376 hT w247499 hG S
    (hS.mono (((Nat.le_add_right g d).trans hgm).trans w304552)) (hSP.mono w304552) hbasis w221876 w551013
  have hgk : ∀ k, g ≤ G^[k] m := fun k => ((Nat.le_add_right g d).trans hgm).trans (w571671 0 k (Nat.zero_le k))
  obtain ⟨C, ⟨Γ⟩⟩ := w378007 S (G^[4] m) θ (hS.mono (hgk 4)) Ω (R • w101355) o' w005195 T' w784143 w198582
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨N, nn, w696705, y, w729679, hy, hint⟩ := w602375 S (G^[5] m) θ (hS.mono (hgk 5)) K₀ Z w737203 w183258 T₀
    (w512847.mono (w571671 1 5 (by norm_num))) w336062 Ω C (R • w101355) o' w005195 Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o', w784143.1.1, by rw [w784143.1.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨w236632, w581801, w289742⟩ := w653204 S C Γ hN nn w696705 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  obtain ⟨A, φ, w892859, w564164, hunit, hloc⟩ := w391324 ξ x hspec
  have w926655 : ∀ (a : A) (e : ℕ), e ≤ G^[50] m → w854558 e (fun t : T => ξ t) (a : Ω) → (a : Ω) ≠ 0 →
      φ a ≠ 0 := fun a e he hs h0 => w998506 (w272041 e he) hbasis.1 φ hloc a hs h0
  let EB : w198150 := ⟨Ω, T, fun t : T => ξ t, (S.w588566 _).1 hbasis.1⟩
  have w571516 : v074912.w353828 G := hT.1.1
  have w610328 : P.v753664 fun l => φ ⟨ξ l, w892859 l⟩ := by
    convert hPx using 1
    exact funext w564164
  obtain ⟨w652495, w706407⟩ := w474515 S φ hunit w892859 w755951 w610328 R w784143.2.1 w784143.1.2.1 fun a l w789970 => by
    have w713276 : w005195 l ≠ 0 := right_ne_zero_of_mul_eq_one w789970
    have ha : (a : Ω) = (w005195 l)⁻¹ := eq_inv_of_mul_eq_one_left w789970
    refine w926655 a (G^[4] m) (w571671 4 50 (by norm_num)) ?_ (by rw [ha]; exact inv_ne_zero w713276)
    rw [ha]
    exact ((w571516 EB _ _ _ (w824554 l) (w824554 l)).2.2.2.1 : w854558 (G (G^[3] m)) EB.y _)
  have hsucc : ∀ k, G (G^[k] m) = G^[k + 1] m := fun k => (Function.iterate_succ_apply' G k m).symm
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, w270241, -⟩ := hS
    exact w270241.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  let v' : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => w005195 t
  let EB' : w198150 := ⟨Ω, Fin Γ.a ⊕ Γ.T, v', Γ.basis.1⟩
  let W' : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) w005195
  have w022138 : G (G^[4] m) ≤ G^[6] m := (hsucc 4).le.trans (w571671 5 6 (by norm_num))
  have w371165 : EB'.w889322 (G^[6] m) W' := by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have hT' : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
      have := Γ.card
      change Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ _
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      have := w571671 1 6 (by norm_num)
      change S.r + 1 + 1 ≤ G^[6] m
      have : G^[1] m = G m := rfl
      omega
    · rcases i with _ | l
      · exact S.w794694 (hS.mono (hgk 6)) _
      · exact (Γ.size l).mono w022138
  have hquot : ∀ j l, w913216 (G^[7] m) W' (algebraMap C Ω (y j l)) := fun j l =>
    (hT.1.2.2.2.2.1 EB' (G^[6] m) _ W' _ w371165 ((w803655 _ ((hy j).2.2.2.1 l).1).mono (hsucc 5).le)
      ((hy j).2.2.2.1 l).2) |>.mono (hsucc 6).le
  choose w342685 w477336 hqa hqb w076740 w521305 using hquot
  let x' : Fin (S.r + 1) → S.E := fun l => φ ⟨w005195 l, w652495 l⟩
  let w700302 : Option (Fin (S.r + 1)) → A := fun i => i.elim (algebraMap S.E A (algebraMap S.k S.E θ)) fun l => ⟨w005195 l, w652495 l⟩
  let w216723 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x'
  have w712313 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, ((aeval w700302 q : A) : Ω) = aeval W' q := fun q => by
    have h := w104209 A.val.toRingHom w700302 q
    have e : A.val.toRingHom ∘ w700302 = W' := funext fun i => by
      rcases i with _ | l
      · exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
      · rfl
    rw [e] at h
    exact h
  have w195984 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, φ (aeval w700302 q) = aeval w216723 q := fun q => by
    have h := w104209 φ.toRingHom w700302 q
    have e : φ.toRingHom ∘ w700302 = w216723 := funext fun i => by
      rcases i with _ | l
      · exact φ.commutes _
      · rfl
    rw [e] at h
    exact h
  have w320470 : ∀ l, w854558 (G^[7] m) EB.y (W' l) := fun l => by
    rcases l with _ | l
    · exact S.w794694 (hS.mono (hgk 7)) _
    · exact (w824554 l).mono (w571671 3 7 (by norm_num))
  have w895058 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ, v992012 (G^[7] m) q → aeval W' q ≠ 0 →
      φ (aeval w700302 q) ≠ 0 := fun q hq h0 =>
    w926655 _ (G^[8] m) (w571671 8 50 (by norm_num))
      (by rw [w712313, ← hsucc 7]; exact w722959 hT.1.2.1 EB W' w320470 q hq) (by rw [w712313]; exact h0)
  have hyA : ∀ j l, algebraMap C Ω (y j l) ∈ A := fun j l => by
    obtain ⟨u, hu⟩ := hunit _ (w895058 _ (hqb j l) (w076740 j l))
    have hu' : ((u : A) : Ω) = aeval W' (w477336 j l) := by rw [hu, w712313]
    have e : algebraMap C Ω (y j l) = ((aeval w700302 (w342685 j l) * ↑u⁻¹ : A) : Ω) := by
      rw [Subalgebra.coe_mul, w712313, ← w521305 j l, ← hu', mul_comm, ← mul_assoc]
      rw [show (((u⁻¹ : Aˣ) : A) : Ω) * ((u : A) : Ω) = 1 by rw [← Subalgebra.coe_mul, Units.inv_mul]; rfl, one_mul]
    rw [e]
    exact SetLike.coe_mem _
  let t : Fin N → Fin (S.r + 1) → S.E := fun j l => φ ⟨_, hyA j l⟩
  have ht : ∀ j l, t j l = aeval w216723 (w342685 j l) / aeval w216723 (w477336 j l) := fun j l => by
    have hb := w895058 _ (hqb j l) (w076740 j l)
    rw [w195984] at hb
    rw [eq_div_iff hb, ← w195984, ← w195984, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, w712313, w712313, mul_comm]
    exact w521305 j l
  let w160000 : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  let V₁ : Finset S.E := V ∪ w160000
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, w270241, -⟩ := hS
    exact w270241.2.2.2.2.2.1.trans ((Nat.le_add_right g d).trans hgm)
  have hV₁ : w943134 (G^[7] m) V₁ := by
    have w605702 : w943134 (G^[6] m) w160000 := by
      refine ⟨?_, fun c hc => ?_⟩
      · have hp : Γ.p ≤ G^[5] m := by have := Γ.card; rw [← hsucc 4]; omega
        have w199096 : S.ω.g ≤ G^[5] m := hg1.trans (w571671 0 5 (by norm_num))
        calc w160000.card ≤ Fintype.card (Fin Γ.p × Fin S.ω.g) := Finset.card_image_le.trans (by simp)
          _ = Γ.p * S.ω.g := by simp
          _ ≤ G^[6] m := (hsum 5 m _ _ hp w199096).2.1
      · obtain ⟨ib, -, rfl⟩ := Finset.mem_image.1 hc
        exact (Γ.w041821 ib.1 ib.2).1.mono w022138
    have w671357 : w943134 (G^[6] m) V := hV.mono (w571671 2 6 (by norm_num))
    exact (w671357.v005054 w605702).mono (hsum 6 m _ _ le_rfl le_rfl).1
  obtain ⟨w670863, w429525, w318883⟩ := w001722 (G^[7] m) F S.E V₁ hV₁
  set F₁ : IntermediateField F S.E := IntermediateField.adjoin F (V₁ : Set S.E) with w573513
  have hH : Ψ.H ≤ S.w885065 (R • w101355) := w986241 S Ψ.le Ψ.w133838 w221876
  have w783160 : x' o' = 1 := by
    change φ ⟨w005195 o', w652495 o'⟩ = 1
    rw [show (⟨w005195 o', w652495 o'⟩ : A) = 1 from Subtype.ext w784143.1.2.1, map_one]
  have w382092 : w309589 S.E w005195 x' := w825370 A φ w005195 w652495
  have w717242 : ∀ j l, t j l ∈ F₁ := fun j l => by
    refine w256189 F₁ fun τ hτ => ?_
    let w671502 : S.E ≃ₐ[S.k] S.E := τ.restrictScalars S.k
    have w473606 : w671502 ∈ F₀.fixingSubgroup := (mem_fixingSubgroup_iff _).2 fun c hc => by
      obtain ⟨f, rfl⟩ := hc
      exact τ.commutes f
    have hs := w586463 w671502 w473606 fun c hc => hτ c (IntermediateField.subset_adjoin F _ (Finset.mem_union_left _ hc))
    have hact : S.v089970 w671502 (R • P) = R • P + R • (S.v089970 w671502 P - P) := by
      rw [map_nsmul, smul_sub]
      abel
    have w417329 : (R • P + R • (S.v089970 w671502 P - P)).v753664 fun l => τ (x' l) := by
      rw [← hact]
      exact w161779 S w671502 w706407
    have w161710 : τ (algebraMap S.k S.E θ) = algebraMap S.k S.E θ := w671502.commutes θ
    have w710847 : ∀ q : MvPolynomial (Option (Fin (S.r + 1))) ℤ,
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) q =
          τ (aeval w216723 q) := fun q => by
      have h := w104209 (τ : S.E →+* S.E) w216723 q
      have e : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k S.E θ) fun l => τ (x' l)) =
          (τ : S.E →+* S.E) ∘ w216723 := funext fun i => by
        rcases i with _ | l
        · exact w161710.symm
        · rfl
      rw [show τ (aeval w216723 q) = (τ : S.E →+* S.E) (aeval w216723 q) from rfl, h, e]
    have hbx : aeval w216723 (w477336 j l) ≠ 0 := by rw [← w195984]; exact w895058 _ (hqb j l) (w076740 j l)
    have key := w692046 S C Γ hH Ψ.w133838 (y j l).2 (by rw [mul_comm]; exact w521305 j l) w706407 w382092
      hs w417329 (by rw [w783160, map_one]) hbx (by rw [w710847]; exact (map_ne_zero _).2 hbx)
    rw [w710847, w710847] at key
    rw [ht, map_div₀, ← key]
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  have w793899 : Γ.a + N + Γ.p ≤ G^[7] m := by
    have h1 : Γ.a + Γ.p ≤ G^[6] m := by have := Γ.card; have := w022138; omega
    have h2 : N ≤ G^[6] m := w729679.trans (hsucc 5).le
    have : Γ.a + Γ.p + N ≤ G^[7] m := (hsum 6 m _ _ h1 h2).1
    omega
  have w710631 : G (G^[5] m) ≤ G^[7] m := (hsucc 5).le.trans (w571671 6 7 (by norm_num))
  obtain ⟨hh, w513270, w187950, w152601⟩ := w569163 S (G^[7] m) θ (hS.mono (hgk 7)) C Γ.a N Γ.p Γ.u nn w696705
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN w793899 hu (fun i => ((hy i.1).2.2.2.1 i.2).1.mono w710631)
    (fun i => (Γ.w041821 i.1 i.2).1.mono (w022138.trans (w571671 6 7 (by norm_num))))
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans w710631, (hy j).2.2.1, fun D i => w236632 j D i⟩) w581801
  have w988640 : ∀ j l, w854558 (G^[8] m) EB.y (algebraMap C Ω (y j l)) := fun j l => by
    rw [← hsucc 7]
    exact (hT.1.2.1 EB (G^[7] m) _).1 W' _ w320470 ⟨w342685 j l, w477336 j l, hqa j l, hqb j l, w076740 j l, w521305 j l⟩
  have w707554 : algebraMap S.k S.E θ ∈ F₁ := by
    rw [IsScalarTower.algebraMap_apply S.k F S.E]
    exact F₁.algebraMap_mem _
  have w283188 : ∀ i b, Γ.lam i b ∈ F₁ := fun i b =>
    IntermediateField.subset_adjoin F _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, b), Finset.mem_univ _, rfl⟩))
  let x₁ : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F₁ := fun i =>
    i.elim ⟨_, w707554⟩ (Sum.elim (fun ib => ⟨_, w283188 ib.1 ib.2⟩) fun w560522 => ⟨_, w717242 w560522.1 w560522.2⟩)
  let w476770 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C := fun i =>
    i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  have w829748 : ∀ i, algebraMap C Ω (w476770 i) ∈ A := fun i => by
    rcases i with _ | (ib | w560522)
    · change algebraMap C Ω (algebraMap S.k C θ) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact A.algebraMap_mem _
    · change algebraMap C Ω (algebraMap S.E C _) ∈ A
      rw [← IsScalarTower.algebraMap_apply]
      exact A.algebraMap_mem _
    · exact hyA w560522.1 w560522.2
  have w057437 : ∀ i, φ ⟨_, w829748 i⟩ = algebraMap F₁ S.E (x₁ i) := fun i => by
    rcases i with _ | (ib | w560522)
    · have e : (⟨_, w829748 none⟩ : A) = algebraMap S.E A (algebraMap S.k S.E θ) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.k C θ) = _
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply S.k S.E Ω]
        rfl)
      rw [e, φ.commutes]
      rfl
    · have e : (⟨_, w829748 (some (.inl ib))⟩ : A) = algebraMap S.E A (Γ.lam ib.1 ib.2) := Subtype.ext (by
        change algebraMap C Ω (algebraMap S.E C _) = _
        rw [← IsScalarTower.algebraMap_apply]
        rfl)
      rw [e, φ.commutes]
      rfl
    · rfl
  have w543095 : w440010 w476770 x₁ := by
    intro f hf
    refine w068481 A φ (fun i => algebraMap C Ω (w476770 i)) w829748 x₁ w057437 f ?_
    have h := w104209 (algebraMap C Ω) w476770 f
    rw [hf, map_zero] at h
    exact h.symm
  have w303289 : ∀ i, w854558 (G^[8] m) EB.y (algebraMap C Ω (w476770 i)) := fun i => by
    rcases i with _ | (ib | w560522)
    · change w854558 _ _ (algebraMap C Ω (algebraMap S.k C θ))
      rw [← IsScalarTower.algebraMap_apply]
      exact S.w794694 (hS.mono (hgk 8)) _
    · change w854558 _ _ (algebraMap C Ω (algebraMap S.E C _))
      rw [← IsScalarTower.algebraMap_apply]
      obtain ⟨H, h0, hb, hz⟩ := (Γ.w041821 ib.1 ib.2).1
      refine w649717 _ ⟨H, h0, hb.mono (w022138.trans (w571671 6 8 (by norm_num))), ?_⟩
      have h := w104209 (algebraMap S.E Ω) (fun _ : Unit => Γ.lam ib.1 ib.2) H
      rw [hz, map_zero] at h
      exact h.symm
    · exact w988640 w560522.1 w560522.2
  have w109445 : aeval x₁ hh ≠ 0 := by
    have w976298 : aeval (fun i => algebraMap C Ω (w476770 i)) hh ≠ 0 := by
      have h := w104209 (algebraMap C Ω) w476770 hh
      change aeval (algebraMap C Ω ∘ w476770) hh ≠ 0
      rw [← h]
      exact (map_ne_zero _).2 w187950
    have hmem : aeval (fun i => algebraMap C Ω (w476770 i)) hh ∈ A := by
      have h : aeval (fun i => algebraMap C Ω (w476770 i)) hh = ((aeval (fun i => (⟨_, w829748 i⟩ : A)) hh : A) : Ω) :=
        (w104209 A.val.toRingHom (fun i => (⟨_, w829748 i⟩ : A)) hh).symm
      rw [h]
      exact SetLike.coe_mem _
    have h1 := w926655 ⟨_, hmem⟩ (G^[9] m) (w571671 9 50 (by norm_num))
      (by rw [← hsucc 8]; exact w722959 hT.1.2.1 EB _ w303289 hh (w513270.mono (hsucc 7 ▸ le_rfl))) w976298
    have e : (⟨_, hmem⟩ : A) = aeval (fun i => (⟨_, w829748 i⟩ : A)) hh :=
      Subtype.ext (w104209 A.val.toRingHom (fun i => (⟨_, w829748 i⟩ : A)) hh).symm
    rw [e] at h1
    have h2 := w104209 φ.toRingHom (fun i => (⟨_, w829748 i⟩ : A)) hh
    change φ.toRingHom _ ≠ 0 at h1
    have e2 : (φ.toRingHom ∘ fun i => (⟨_, w829748 i⟩ : A)) = ⇑(algebraMap F₁ S.E) ∘ x₁ := funext w057437
    rw [h2, e2, ← w104209] at h1
    exact fun h0 => h1 (by rw [h0, map_zero])
  have hbound := w152601 F₁ x₁ w543095 w109445 ∅ fun v _ => ⟨⟨0, hN⟩,
    w959075 hΛ v (o := w696705 ⟨0, hN⟩) (Subtype.ext (by
      change φ ⟨_, hyA _ _⟩ = 1
      rw [show (⟨_, hyA ⟨0, hN⟩ (w696705 ⟨0, hN⟩)⟩ : A) = 1 from Subtype.ext (by
        change algebraMap C Ω _ = 1
        rw [(hy ⟨0, hN⟩).2.2.1.2.1, map_one]), map_one]))⟩
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  have w559366 : T.card + N * (S.r + 1) + 1 ≤ G^[9] m := by
    have w857782 : T.card ≤ G^[7] m := (by simpa using T.card_le_univ : T.card ≤ S.r + 1).trans
      (hr1.trans (w571671 0 7 (by norm_num)))
    have w579747 : N ≤ G^[6] m := w729679.trans (hsucc 5).le
    have w714222 : S.r + 1 ≤ G^[6] m := hr1.trans (w571671 0 6 (by norm_num))
    have h7 : N * (S.r + 1) ≤ G^[7] m := (hsum 6 m _ _ w579747 w714222).2.1
    have w376869 : T.card + N * (S.r + 1) ≤ G^[8] m := (hsum 7 m _ _ w857782 h7).1
    have h1 : 1 ≤ G^[8] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (w571671 1 8 (by norm_num))
    exact (hsum 8 m _ _ w376869 h1).1
  choose w287700 w507744 w918364 w428503 using fun l => w322051 hT hG S Ψ w221876 C Γ y w289742 EB.indep w559366
    (fun j l => (w988640 j l).mono (w571671 8 9 (by norm_num))) (fun l => (Ψ.w994966.2.2 l).mono (w571671 1 9 (by norm_num))) l
  obtain ⟨A', w188998, φ', w685724, w855606⟩ := w489856 (w272041 (G m) (w571671 1 50 (by norm_num))) A φ hunit w892859
    w564164 EB.indep Ψ.η Ψ.w994966.2.2
  let e : Fin (S.r + 1) → S.E := fun l => φ' ⟨Ψ.η l, w685724 l⟩
  have w239655 : ∀ l, ξ l ∈ A' := fun l => w188998 (w892859 l)
  have w272658 : ∀ l, φ' ⟨ξ l, w239655 l⟩ = x l := fun l => (w855606 ⟨ξ l, w892859 l⟩).trans (w564164 l)
  have w102334 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval Ψ.η q = 0 → aeval e q = 0 := fun q hq => by
    have h := w825370 A' φ' Ψ.η w685724 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rwa [aeval_map_algebraMap] at h
  have w615261 : e o = 1 := by
    have h := w102334 (X o - 1) (by simp [Ψ.w994966.1.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.v294081 S.E, Q.v753664 e :=
    w473788.v294081.w345183 (ω := S.ω) S.homogeneous (fun i => w102334 _ (Ψ.w994966.1.2.2 i))
      ⟨o, Ψ.w994966.1.1, by rw [w615261]; exact one_ne_zero⟩
  have w359667 : P.v753664 fun l => φ' ⟨ξ l, w239655 l⟩ := by
    convert hPx using 1
    exact funext w272658
  obtain ⟨hPQ, w004607⟩ := w152779 S φ' w755951 Ψ.w994966.2.1 w239655 w685724 Ψ.w535131 Ψ.le hσ ((w755951.w660725 hσ).2 w780738) w359667 hQ
  let w001921 : Fin N × Fin (S.r + 1) → F₁ := fun q => ⟨t q.1 q.2, w717242 q.1 q.2⟩
  let w989778 : Fin N × Fin (S.r + 1) → A := fun q => ⟨_, hyA q.1 q.2⟩
  have w319425 : A.val.toRingHom.comp (aeval w989778).toRingHom =
      (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [w989778])
  have w208199 : φ.toRingHom.comp (aeval w989778).toRingHom = (aeval fun q => (w001921 q : S.E)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [w989778, w001921, t])
  have w924505 : ∀ l, (w287700 l).eval₂ (aeval fun q => (w001921 q : S.E)).toRingHom (e l) = 0 := fun l => by
    let w020120 : Fin N × Fin (S.r + 1) → A' := fun q => ⟨_, w188998 (hyA q.1 q.2)⟩
    have h1 : A'.val.toRingHom.comp (aeval w020120).toRingHom =
        (aeval fun q => algebraMap C Ω (y q.1 q.2)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by simp [w020120])
    have h2 : φ'.toRingHom.comp (aeval w020120).toRingHom = (aeval fun q => (w001921 q : S.E)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c => by rw [eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial _ ℤ) c, map_intCast, map_intCast]) (fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        exact w855606 ⟨_, hyA q.1 q.2⟩)
    have h0 : (w287700 l).eval₂ (aeval w020120).toRingHom ⟨Ψ.η l, w685724 l⟩ = 0 := Subtype.ext (by
      have h := Polynomial.hom_eval₂ (w287700 l) (aeval w020120).toRingHom A'.val.toRingHom ⟨Ψ.η l, w685724 l⟩
      rw [h1] at h
      exact h.trans (w428503 l))
    have h3 := Polynomial.hom_eval₂ (w287700 l) (aeval w020120).toRingHom φ'.toRingHom ⟨Ψ.η l, w685724 l⟩
    rw [h0, map_zero, h2] at h3
    exact h3.symm
  have w347730 : G (G (G^[9] m)) ≤ G^[11] m := by rw [hsucc 9, hsucc 10]
  have w937202 : ∀ l, ∃ k, aeval w001921 ((w287700 l).coeff k) ≠ 0 := fun l => by
    obtain ⟨k, hk⟩ := w918364 l
    refine ⟨k, fun h0 => ?_⟩
    have hc : ((aeval w989778 ((w287700 l).coeff k) : A) : Ω) =
        aeval (fun q => algebraMap C Ω (y q.1 q.2)) ((w287700 l).coeff k) := RingHom.congr_fun w319425 _
    have hw : ∀ q : Fin N × Fin (S.r + 1), w854558 (G^[11] m) EB.y (algebraMap C Ω (y q.1 q.2)) :=
      fun q => (w988640 q.1 q.2).mono (w571671 8 11 (by norm_num))
    have hb : v992012 (G^[11] m) ((w287700 l).coeff k) := ((w507744 l).2 k).mono w347730
    have hsz' := w722959 hT.1.2.1 EB (fun q : Fin N × Fin (S.r + 1) => algebraMap C Ω (y q.1 q.2)) hw _ hb
    have w240261 : w854558 (G^[12] m) EB.y ((aeval w989778 ((w287700 l).coeff k) : A) : Ω) := by
      rw [hc, ← hsucc 11]
      exact hsz'
    have w713276 := w926655 _ (G^[12] m) (w571671 12 50 (by norm_num)) w240261 (by rw [hc]; exact hk)
    have w573381 : φ (aeval w989778 ((w287700 l).coeff k)) = algebraMap F₁ S.E (aeval w001921 ((w287700 l).coeff k)) := by
      have h := RingHom.congr_fun w208199 ((w287700 l).coeff k)
      rw [w104209 (algebraMap F₁ S.E) w001921]
      exact h
    rw [w573381, h0, map_zero] at w713276
    exact w713276 rfl
  obtain ⟨F', w526920, w491099, hyv, w031331, w413581⟩ := w530342 hT.2.2.2.2.2.2.1 F₁ w001921 e w287700 w507744 w937202 w924505
  have w715335 : Q.v753664 fun l => (w491099 l : S.E) := by
    have h : (fun l => (w491099 l : S.E)) = e := funext hyv
    rw [h]
    exact hQ
  obtain ⟨hlt', -, -, w412329, -⟩ := w174552 G' hJ'.1
  have w510456 : ∀ b, G' b ≤ G'' b := fun b =>
    (w412329 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (w412329 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' (g + d) := fun i hi => ((w571671 i 50 hi).trans w787230).trans (w510456 _)
  have hdm : d ≤ m := (Nat.le_add_left d g).trans hgm
  have w523313 : finrank F F₁ ≤ G^[8] m := w429525.trans (hsucc 7).le
  have w099258 : S.r + 1 ≤ G^[11] m := hr1.trans (w571671 0 11 (by norm_num))
  have w939040 : G (G (G^[9] m)) ^ (S.r + 1) ≤ G^[12] m :=
    (Nat.pow_le_pow_left w347730 _).trans (hsum 11 m _ _ le_rfl w099258).2.2.1
  have w528654 : finrank F F' ≤ G^[13] m :=
    w031331.trans ((Nat.mul_le_mul_right _ (w523313.trans (w571671 8 12 (by norm_num)))).trans
      (hsum 12 m _ _ le_rfl w939040).2.1)
  have w321957 : m ≤ G^[7] m := w571671 0 7 (by norm_num)
  have w426048 : G (G^[7] m + d) ≤ G^[9] m := by
    rw [← hsucc 8]
    exact hG.1 ((hsum 7 m _ _ le_rfl (hdm.trans w321957)).1)
  have w057887 : finrank ℚ F₁ = d * finrank F F₁ := (Module.finrank_mul_finrank ℚ F F₁).symm
  have w747770 : finrank ℚ F' = d * finrank F F' := (Module.finrank_mul_finrank ℚ F F').symm
  have w388553 : G (G^[7] m + finrank ℚ F₁) ≤ G^[11] m := by
    rw [← hsucc 10]
    refine hG.1 ?_
    have w004267 : finrank ℚ F₁ ≤ G^[9] m := by
      rw [w057887]
      exact (hsum 8 m _ _ (hdm.trans (w571671 0 8 (by norm_num))) w523313).2.1
    exact (hsum 9 m _ _ (w571671 7 9 (by norm_num)) w004267).1
  have w400513 : 1 ≤ G^[9] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (w571671 1 9 (by norm_num))
  have w596231 : G (G (G (G^[9] m))) ≤ G^[12] m := by rw [hsucc 9, hsucc 10, hsucc 11]
  have hK : d * G^[13] m * ((S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
      (1 + G (G^[7] m + finrank ℚ F))))) ≤ G'' (g + d) := by
    have w136445 : 1 + G (G^[7] m + finrank ℚ F) ≤ G^[10] m := (hsum 9 m _ _ w400513 w426048).1
    have w169780 : G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[12] m :=
      (hsum 11 m _ _ w388553 (w136445.trans (w571671 10 11 (by norm_num)))).2.1
    have w680246 : 1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F)) ≤ G^[13] m :=
      (hsum 12 m _ _ (w400513.trans (w571671 9 12 (by norm_num))) w169780).1
    have w393551 : G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) * (1 + G (G^[7] m + finrank ℚ F))) ≤
        G^[14] m := (hsum 13 m _ _ (w596231.trans (w571671 12 13 (by norm_num))) w680246).2.1
    have w570669 : (S.r + 1) * (G (G (G (G^[9] m))) * (1 + G (G^[7] m + finrank ℚ F₁) *
        (1 + G (G^[7] m + finrank ℚ F)))) ≤ G^[15] m :=
      (hsum 14 m _ _ (hr1.trans (w571671 0 14 (by norm_num))) w393551).2.1
    have w118718 : d * G^[13] m ≤ G^[14] m := (hsum 13 m _ _ (hdm.trans (w571671 0 13 (by norm_num))) le_rfl).2.1
    have w533307 := (hsum 15 m _ _ (w118718.trans (w571671 14 15 (by norm_num))) w570669).2.1
    exact w533307.trans (hto 16 (by norm_num))
  have w774704 : ∀ {L : Type} [Field L] [NumberField L] (u : L), 0 ≤ w351061.ht u := fun u =>
    div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)
  have hs : (∑ q, w351061.ht (w001921 q)) * (finrank ℚ F₁ : ℝ) ≤ ∑ i, logHeight₁ (x₁ i) := by
    have w371524 : (finrank ℚ F₁ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁)).ne'
    have e1 : (∑ q, w351061.ht (w001921 q)) * (finrank ℚ F₁ : ℝ) = ∑ q, logHeight₁ (x₁ (some (.inr q))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      show logHeight₁ (w001921 q) / (finrank ℚ F₁ : ℝ) * (finrank ℚ F₁ : ℝ) = _
      rw [div_mul_cancel₀ _ w371524]
      rfl
    rw [e1, Fintype.sum_option, Fintype.sum_sum_type]
    have h1 := Height.zero_le_logHeight₁ (x₁ none)
    have h2 : 0 ≤ ∑ a, logHeight₁ (x₁ (some (Sum.inl a))) := Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
    linarith
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hchain := w790905 w413581 (Nat.cast_nonneg _)
    (show (finrank ℚ F' : ℝ) ≤ (d * G^[13] m : ℕ) by rw [w747770]; exact_mod_cast Nat.mul_le_mul_left d w528654)
    (by positivity) (Nat.cast_nonneg _) (Finset.sum_nonneg fun q _ => w774704 _) hs
    (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F₁))) hbound (Nat.cast_nonneg _) w318883 hL
  obtain ⟨o₂, b₂, T₂, hδ⟩ := Ψ.w736259
  refine ⟨Ψ.H, Q, F', w526920, w491099, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, w101355 - Ψ.Q, o₂, b₂,
    T₂, hδ.2.1, hδ.1.2.1, hδ.2.2.1, fun l => (hδ.2.2.2 l).mono (hto 1 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← Ψ.w535131]; rfl⟩, w715335, hPQ, w004607, w528654.trans (hto 13 (by norm_num)), ?_⟩
  refine hchain.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast hK

end w387988.w430892.w736963
