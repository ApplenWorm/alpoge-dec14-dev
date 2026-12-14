import P.M58933
import P.M76520

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w441269.S
open Matrix Complex w581521.L w581521.LT.M
open W (w039537 w093127 w137743 w997872)
open w926680 (w871141 w373212 w697109)
open LT.A (w509195 v921748)
open Top.U (w972854 w246276)
open w399838.w424436 (w961495 w013658 w705646 w785210 w061410 w389279 w774495 w244288 up w583709 w428646 w174985 w661304 w063907 w639463 w060798 w669405 w229536 w047662 w073037 w747043 w428210 w959608)
open w399838.w424436.w639392
open w399838.w060607 (w758391 w031921 w511838 w128281 w172116)
variable {D : w063846} {J : w295602 D.n ℝ} {E : w559729} {𝔉 𝔊 : ℕ → ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing
theorem w761385 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.w290982 D.L J E A ⊤) {ϖ s col} (w513829 : J ∈ D.X) (cm : Lie.w296332 E) (w338389 : P.v359527)
    (w : w977970 A ϖ s col) : ∃ ρ, w254209 D J E (fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (v817012 A ϖ s col Finset.univ) ρ ∧
      ((∀ i, ρ (P.e i) = w842049 s i ∧ ρ (P.f i) = (w842049 s i)ᵀ) ∧ ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) ∧
      (∀ σ, ∃ q : ℚ, v132842 ρ σ (v337716 J) = diagonal fun p : s => I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ))) ∧ ∀ i, ∃ N : ℕ, 0 < N ∧ ∀ σ,
        (v132842 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i) * v132842 ρ σ (ad D.L ℂ (P.e i) *ᵥ P.f i)).trace =
          @ite _ (v921748 E σ.symm (.refl ℂ)) (Classical.dec _) N 0 := by
  have pt : J ∈ w715738 D.L := connectedComponentIn_subset _ _ w513829
  have : LieAlgebra.IsKilling ℂ (G D.L) := LT.w881889 D.L ℂ pt
  have d := w771953 P.w133764.1
  have r' := w280824 w.two w.neg w.w785338 w.w236842
  have top := w369169.top P pt cm
  obtain ⟨sf, w072722⟩ : _ ∧ v667774 (L := G D.L) A P.e P.f := w369169.w072722 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ', w463897, val', z'⟩ := w072722.v416055 d w.two ne r' w094302 top
  have w379932 : ∀ i, w248530 A ϖ s col (Pi.single i 1) = w842049 s i := fun i => Matrix.ext w.w101976
  have sk := w313531 (w628957 D.L) w457624 w533836 (fun i => (P.mem i).2.2) top w463897 val' z' sf
  have w595371 := fun x => v569334 (x := x) top w463897 val' w072722 r' d w.two ne fun i => w379932 i ▸ w.w205532 i
  have dq := fun σ : w509195 => v930599 (L := G D.L) (x := σ.symm ∘ v337716 J) w463897 val' z' w072722 d (w913999 w.two w.w785338 w.w236842) (γ := σ.symm I) (μ := P.μ σ)
    fun i => ⟨(w223442 (P.w375690 σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (w223442 (w369169.v229546 P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  have w733844 : ∀ σ : w509195, v921748 E σ (.refl ℂ) ∨ ∀ i, ρ' (σ ∘ P.e i) = 0 ∧ ρ' (σ ∘ P.f i) = 0 := fun σ => (w338389 σ).imp_right fun u i =>
    ⟨z' _ (u i), (smul_eq_zero.1 ((ρ'.map_smul _ _).symm.trans ((congrArg ρ' (w369169.w302158 P cm σ i).symm).trans (z' _ (w745237 (w628957 D.L) w457624
      w533836 (fun i => (P.mem i).2.2) sf (u i)))))).resolve_left ((w369169.w072722 P cm σ).1 i).1⟩
  have l := w.v540313 (I := Finset.univ)
  have ran := all top ((v817012 A ϖ s col Finset.univ).comap ρ') fun x u => Submodule.mem_comap.2 (by rw [z' x u]; exact zero_mem _)
  obtain ⟨ρ, rfl⟩ : ∃ ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 s, ρ = ρ' := ⟨_, rfl⟩
  have lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x := w463897
  have val : ∀ i, ρ (P.e i) = w842049 s i ∧ ρ (P.f i) = (w842049 s i)ᵀ := val'
  replace w733844 : ∀ σ : w509195, _ ∨ ∀ i, ρ (σ ∘ P.e i) = 0 ∧ ρ (σ ∘ P.f i) = 0 := w733844
  replace dq : ∀ σ : w509195, ∃ q : ℚ, ρ (σ.symm ∘ v337716 J) = diagonal fun p : s => σ.symm I * (q - (p.1 ⬝ᵥ P.μ σ : ℤ)) := dq
  have m0 : ∀ i, ρ (P.e i) ∈ v817012 A ϖ s col Finset.univ ∧ ρ (P.f i) ∈ v817012 A ϖ s col Finset.univ := fun i => by
    rw [(val i).1, (val i).2, ← w379932]; exact l.1.2 i (Finset.mem_univ i)
  have m1 : ∀ y x, ρ y ∈ v817012 A ϖ s col Finset.univ → ρ x ∈ v817012 A ϖ s col Finset.univ →
      ρ (ad D.L ℂ y *ᵥ x) ∈ v817012 A ϖ s col Finset.univ := fun y x u v => by rw [lie]; exact l.1.1 _ u _ v
  have w597002 : ∀ i p q, w842049 s i p q ∈ E := fun i p q => by rw [w842049, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  let V : Submodule ℂ (w295602 D.n ℂ) := ⨅ (σ : w509195) (_ : ¬ v921748 E σ (.refl ℂ)), (LinearMap.ker ρ).comap (LT.A.S σ)
  have hV : ∀ x, x ∈ V ↔ ∀ σ, v921748 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0 := fun x => by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, or_iff_not_imp_left]; rfl
  refine ⟨ρ, ⟨⟨w513829, cm, w.w942729 w.con, fun p => ⟨prod_mem fun i _ => zpow_mem (inv_mem (neg_mem (w369169.w879939 P cm i))) _, ?_,
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 (sf i).1))⟩⟩, lie, w348291 ρ lie (fun i =>
    ⟨(P.mem i).2.1, by rw [(val i).1]; exact w597002 i, by rw [(val i).2]; exact fun p q => w597002 i q p⟩) z' top, sk, fun x b => w128633 pt (ext_of_mulVec_single
    fun l => (w369169.gen P (LinearMap.ker (ad D.L ℂ x).mulVecLin) (fun x u y v => ?_) (fun σ i => ?_) _).trans (zero_mulVec _).symm),
    ran m0 fun i x u => ⟨(m1 _ x (m0 i).1 u :), (m1 _ x (m0 i).2 u :)⟩, fun X u => (mem_lowerBounds.1 l.2 (V.map ρ) ⟨?_, fun i _ => ⟨⟨_, (hV _).2 fun σ => (w733844 σ).imp_right fun y =>
    (y i).1, (val i).1.trans (w379932 i).symm⟩, _, (hV _).2 fun σ => (w733844 σ).imp_right fun y => (y i).2, (val i).2.trans
    (congrArg _ (w379932 i).symm)⟩⟩ u).imp fun x y =>
    ⟨y.2, (hV x).1 y.1⟩, fun σ x => ?_⟩, ⟨val, fun x u => z' x u⟩, fun σ => (dq σ).imp fun q e => by simp [v132842, e, w721151], fun i => ?_⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [Lie.w059037, v511422, u, v, w611040, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad D.L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : w295602 D.n ℂ) := congrArg (fun w : w295602 D.n ℂ => σ ∘ w) (w595371 _ (b σ.symm) i).1
    rwa [w059512, w445960, v356608] at this
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, (hV _).2 fun σ => ((hV y).1 v σ).imp_right fun u => by rw [w059512, lie, u]; simp, lie x y⟩
  · obtain ⟨q, e⟩ := dq σ
    ext p p'
    simp only [lie, e, v201174, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
    ring
  obtain ⟨p, p1, p2⟩ := w.w780557 i
  refine ⟨∑ p : s, (wt A ϖ p i).natAbs ^ 2, Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨p, p1⟩, Finset.mem_univ _, by simp [p2]⟩,
    fun σ => ?_⟩
  have H : ρ (ad D.L ℂ (P.e i) *ᵥ P.f i) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by
    rw [lie, (val i).1, (val i).2]; exact w913999 w.two w.w785338 w.w236842 i
  have w680519 : LT.A.w231743 E (LT.A.B D.L (P.e i) (P.f i)) := .w059037 (fun k => ((P.mem i).2.1 k).1) fun k => ((P.mem i).2.1 k).2
  rw [v132842, ← map_mul, w947523]
  split_ifs with u
  · rw [← map_natCast σ, ← Int.cast_natCast]
    rcases u.symm.v224196 cm with y | y
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = ad D.L ℂ (P.e i) *ᵥ P.f i from w680519.congr y, H]; simp [pow_two]
    · rw [show σ.symm ∘ (ad D.L ℂ (P.e i) *ᵥ P.f i) = -(ad D.L ℂ (P.e i) *ᵥ P.f i) from
        (w680519.conj y).trans ((LT.A.w881442 P).v156606 i), map_neg, neg_mul_neg, H]
      simp [pow_two]
  · rw [w059512, lie, ((w733844 _).resolve_left u i).1]; simp
theorem w230907 {r N₀ : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.w290982 D.L J E A ⊤) {s : Finset (w719592 r)} (w513829 : J ∈ D.X) (cm : Lie.w296332 E)
    (g₀ : w399838.w265480 𝔉) (ln : w013658 𝔉) (sl : w399838.w424436.w812906 N₀ D.L) (sp : w399838.w424436.w467740 N₀ P) (ci : Fintype.card s ≤ N₀) {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 s}
    (lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (w569478 : (∀ i, ρ (P.e i) = w842049 s i ∧ ρ (P.f i) = (w842049 s i)ᵀ) ∧
      ∀ x, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → ρ x = 0) (k) : w399838.w424436.w943200 (𝔉^[7] N₀) (ρ (Pi.single k 1)) := by
  have l := w399838.w424436.up g₀ N₀ 0 2
  have B := w244288 g₀ sl.1 2
  have e : ∀ i, w399838.w424436.w943200 (𝔉^[2] N₀) (w842049 s i) := fun i p q => by
    rw [w842049, of_apply]; split_ifs; exacts [w428646 B, w031921 (w583709 B)]
  refine w687699 g₀ ln (ci.trans l) (sl.mono l) lie (fun W u => ?_) k
  have u1 := fun i => u _ ((sp.2 i).1.mono l) ((w569478.1 i).1.symm ▸ e i)
  have w780697 := fun i => u _ ((sp.2 i).2.mono l) (by rw [(w569478.1 i).2]; exact fun p q => e i q p)
  have v : ∀ x : w295602 D.n ℂ, (of fun (i : (Fin r ⊕ Fin r) × Fin D.n) j => ad D.L ℂ (i.1.elim P.e P.f) i.2 j) *ᵥ x = 0 ↔
      ∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0 := fun x => by
    have a : ∀ y, ad D.L ℂ x *ᵥ y = 0 ↔ ad D.L ℂ y *ᵥ x = 0 := fun y => by rw [w605519, neg_eq_zero]
    simp only [a]
    exact ⟨fun h i => ⟨funext fun j => congrFun h (.inl i, j), funext fun j => congrFun h (.inr i, j)⟩, fun h => funext fun ⟨i, j⟩ => by
      cases i; exacts [congrFun (h _).1 j, congrFun (h _).2 j]⟩
  have z : ∀ x : w295602 D.n ℂ, (∀ i, ad D.L ℂ x *ᵥ P.e i = 0 ∧ ad D.L ℂ x *ᵥ P.f i = 0) → x ∈ W := fun x y => Submodule.span_le.2
    (fun y p => (u y p.2.1 (by rw [w569478.2 y ((v y).1 p.1)]; exact fun _ _ => w031921 (w583709 B))).1)
    (((ln _ _ _ _ 0 ⊤ (w774495 g₀ sl.1) ((Fintype.card_fin _).trans_le (sl.2.1.trans (w389279 g₀ N₀))) (fun ⟨i, j⟩ k => by
      cases i; exacts [w747043 g₀ sl (sp.2 _).1 j k, w747043 g₀ sl (sp.2 _).2 j k]) fun _ => w031921 (w583709 (w774495 g₀ sl.1))).1 fun _ =>
      ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).1 x ((v x).2 y))
  exact all (L := G D.L) (w369169.top P (connectedComponentIn_subset _ _ w513829) cm) W z (fun i => ⟨(u1 i).1, (w780697 i).1⟩)
    fun i x y => ⟨(u1 i).2 x y, (w780697 i).2 x y⟩
theorem w546480 (hg : w961495 𝔉 𝔊) (ln : w013658 𝔉) (w537204 : w705646 𝔉) (w524655 : w785210 𝔉) (fs : w061410) (lv : w249175) : w399838.w424436.w167015 𝔊 :=
    fun D N₀ J E r A P ϖ s col n sd sp w222901 lw w516829 w513829 cm w338389 w hn => by
  classical
  have pt : J ∈ w715738 D.L := connectedComponentIn_subset _ _ w513829
  have := cm.1
  have cr : ∀ (σ : w509195) i, (((-(σ (P.c i)).re)⁻¹ : ℝ) : ℂ) = (-σ (P.c i))⁻¹ := fun σ i => by
    rw [ofReal_inv, ofReal_neg, conj_eq_iff_re.1 ((w369169.w072722 P cm σ).1 i).2.1]
  obtain ⟨ρ, R, w569478, dq, w150603⟩ := w761385 P w513829 cm w338389 w
  choose q dq using dq
  have g₀ := hg.1
  have B := w244288 g₀ sd.1
  have l := fun k => w399838.w424436.up g₀ N₀ 0 k k.zero_le
  have ci : Fintype.card s ≤ N₀ := (Fintype.card_coe s).trans_le w222901
  obtain ⟨-, -, ⟨K, w451517, w488808, w091031⟩, -, w353047⟩ := w537204 N₀ E sd.1 sp.1
  obtain ⟨m, lm, β, γ, f, sβ⟩ : ∃ m ≤ 𝔉^[2] N₀, ∃ β : Matrix s (Fin m) ℂ, ∃ γ, LT.M.w196953 β γ K ∧ w399838.w424436.w943200 (𝔉^[1] N₀) β :=
    let ⟨β, γ, f, u, _⟩ := fs _ E K s (B 1) w488808 w091031
    ⟨_, (Fintype.card_prod _ _).trans_le (w440130 g₀ (B 1) (ci.trans (l 1)) ((Fintype.card_fin _).trans_le w451517)), β, γ, f, u⟩
  have st := fun a => LT.A.w110118 cm (a := a)
  obtain ⟨α, a1, sα, a2, a3⟩ := (w353047 cm).2.1
  obtain ⟨F, _, hF⟩ := w330254 E
  obtain ⟨K'⟩ := w596096 F
  have re : ∀ σ : w509195, ∀ x ∈ F, (σ x).im = 0 := fun σ x u =>
    conj_eq_iff_im.1 ((cm.2.2 σ x ((hF x).1 u).1).2.symm.trans (congrArg _ ((hF x).1 u).2))
  obtain ⟨x, x1, w986635, w838305⟩ := (w537204 _ F (B 1) ((w353047 cm).1 F hF)).2.2.2.1 K' (fun t => -(K'.s t α).im * (-1) ^ n (K'.s t)) (fun t => re _)
    fun t => mul_ne_zero
    (neg_ne_zero.2 fun u => cm.2.1.elim fun b y => y.2 (conj_eq_iff_im.1 ((K'.s t).injective ((cm.2.2 _ b y.1).2.trans
      (a3 (w199037 _) _ (conj_eq_iff_im.2 u) b y.1))))) (zpow_ne_zero _ (by norm_num))
  have w274113 := (hF x).1 x1
  have hE := fun p => (R.mem.2.2.2 p).1
  obtain ⟨ψ, hψ⟩ := K.w661940 (w936330 (w936330 (M := βᴴ) (fun p q => st _ (f.w841755 q p)) (N := diagonal ((α * x) • fun p : s =>
    ∏ i, (-P.c i)⁻¹ ^ p.1 i)) fun p q => by
      rw [diagonal_apply]; split_ifs; exacts [mul_mem (mul_mem a1 w274113.1) (hE p), zero_mem _]) f.w841755)
  obtain ⟨a, ha⟩ := f.w200996 (X := α • 1) fun p q => mul_mem a1 (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
  choose ϱ w041845 using fun k => f.w200996 (R.w536605 k)
  have w343542 := w469459 w041845
  have d0 : ∀ σ, I * (2 * n σ + 1 - 2 * q σ : ℝ) = I * (2 * n σ + 1) - 2 * v132842 ρ σ (v337716 J) ⟨0, w.z.1⟩ ⟨0, w.z.1⟩ := fun σ => by
    rw [dq]; simp; ring
  obtain ⟨z, w555943⟩ := f.w285861 (X := fun σ => (I * (2 * n σ + 1 - 2 * q σ : ℝ)) • 1) (fun σ τ e => by
    rw [d0, d0, (hn τ σ).1 e, f.w683382 (w343542 _) σ, f.w683382 (w343542 _) τ, w802607 f.w841755 e, w802607 f.w894435 e]) fun σ => by
    rw [d0, d0, (hn σ (w199037 σ)).2 fun _ _ => rfl, f.v029958 (show Q β (fun σ => v132842 ρ σ (v337716 J)) (v708981 (∑ k, J k • w093127 (ϱ k))) by
      rw [w256543]; exact w343542 _) σ, w358447]
    simp only [map_apply, star_sub, star_mul', star_add, star_star, star_ofNat, star_intCast, star_one,
      show star I = -I from conj_I]
    congr 1; push_cast; ring
  have w305028 : ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) ∈ E := fun i => Set.mem_of_eq_of_mem (cr (.refl ℂ) i) (inv_mem (neg_mem (w369169.w879939 P cm i)))
  obtain ⟨w797567, sc, -, w527557⟩ := w524655 D N₀ J E r A ⊤ P (w428210.1 sd).1 w513829 cm sp
  replace w527557 := w527557 w889875
  have w439196 := w230907 P w513829 cm g₀ ln (w428210.1 sd).1 sp ci R.lie w569478
  have sh : w399838.w424436.w734571 (𝔉^[4] N₀) fun p : s => ∏ i, (-P.c i)⁻¹ ^ p.1 i := fun p => w669405 (F := 𝔉) g₀ (B 3)
    ((Finset.card_fin r).trans_le ((w797567.trans sd.2.1.1).trans (l 3))) fun i _ =>
      w084356 (F := 𝔉) g₀ (B 2) (w128281 (w060798 (F := 𝔉) g₀ (B 1) (sc i))) ((lw _ p.2 i).trans (Int.ofNat_le.2 (l 2)))
  have w151122 : w399838.w424436.w943200 (𝔉^[8] N₀) (ψ.map (Rat.cast : ℚ → ℂ)) := by
    rw [hψ]
    exact w073037 (F := 𝔉) g₀ (B 7) ((Finset.card_fin _).trans_le (w451517.trans (w399838.w424436.up g₀ N₀ 1 7))) fun t _ => w110666 _ (w047662 (F := 𝔉) g₀ (B 6) (ci.trans (l 6))
      (w047662 (F := 𝔉) g₀ (B 5) (ci.trans (l 5)) (fun i j => w758391 (w174985 (starRingEnd ℂ) (sβ j i)) (w399838.w424436.up g₀ N₀ 1 5)) (w711113 (B 5) fun p =>
        w063907 (F := 𝔉) g₀ (B 4) (w758391 (w063907 (F := 𝔉) g₀ (B 2) (w758391 sα (w399838.w424436.up g₀ N₀ 1 2)) w986635) (w399838.w424436.up g₀ N₀ 3 4)) (sh p))) (sβ.mono (w399838.w424436.up g₀ N₀ 1 6)))
  have w537118 := w011156 g₀ (B 2) ln (ci.trans (l 2)) f lm (sβ.mono (w399838.w424436.up g₀ N₀ 1 2)) (X := α • 1) (by
    rw [smul_one_eq_diagonal]; exact w711113 (B 2) fun _ => w758391 sα (w399838.w424436.up g₀ N₀ 1 2)) ha
  have sz := w733864 g₀ (B 10) ln (ci.trans (l 10)) f (lm.trans (w399838.w424436.up g₀ N₀ 2 10)) (sβ.mono (w399838.w424436.up g₀ N₀ 1 10)) w555943 fun σ => by
    have u : |2 * n σ + 1| ≤ (𝔉^[8] N₀ : ℕ) := by
      have := (w440130 g₀ sd.1 (w583709 sd.1 (k := 3)) le_rfl).trans (w399838.w424436.up g₀ N₀ 1 8)
      have := w583709 sd.1 (k := 1)
      have := abs_le.1 (w516829 σ)
      exact abs_le.2 ⟨by omega, by omega⟩
    have u1 := w511838 (K := ℂ) u (w583709 (B 8))
    have w780697 := w511838 (K := ℂ) (c := 2) (Int.ofNat_le.2 (w583709 (B 8) (k := 2))) (w583709 (B 8))
    push_cast at u1 w780697
    rw [d0, smul_one_eq_diagonal, w863037, Matrix.sum_apply]
    exact w711113 (B 10) fun _ => w639463 (F := 𝔉) g₀ (B 9) (w063907 (F := 𝔉) g₀ (B 8) (w563144 (B 8)) u1) (w063907 (F := 𝔉) g₀ (B 8) w780697 (w229536 (F := 𝔉) g₀ (B 7)
      ((Finset.card_fin _).trans_le (sd.2.1.1.trans (l 7))) (fun k => w758391 (w174985 ofRealHom (w527557 k)) (w399838.w424436.up g₀ N₀ 1 7)) fun k => w110666 σ (w439196 k) _ _))
  refine ⟨fun i => (-(P.c i).re)⁻¹, fun i => ⟨w305028 i, w369169.v458770 P pt cm (.refl ℂ) i⟩, ρ, m, lm.trans (hg.v858917 N₀ 2), β, ϱ, ψ, a, z, ?_⟩
  simp only [show ∀ i, (((-(P.c i).re)⁻¹ : ℝ) : ℂ) = (-P.c i)⁻¹ from cr (.refl ℂ)]
  refine ⟨?_, ⟨w959608 (hg.v858917 N₀ 0) sd, w527557.mono (hg.v858917 N₀ 1), sp.1.mono (hg.v858917 N₀ 0), ci.trans (hg.v858917 N₀ 0), fun k => (w439196 k).mono (hg.v858917 N₀ 7)⟩,
    sh.mono (hg.v858917 N₀ 4), sβ.mono (hg.v858917 N₀ 1), fun i j => w758391 (w661304 (Rat.castHom ℂ) Rat.cast_injective (w151122 i j)) (hg.v858917 N₀ 8),
    w399838.w424436.w943200.mono (hg.v858917 N₀ 4) w537118, fun i j => w758391 (w661304 ofRealHom ofReal_injective (sz i j)) (hg.v858917 N₀ 12)⟩
  clear sz w537118 w151122 sh w439196 w527557 sc w797567 w986635 sα sβ lm w353047 w488808 w091031 w451517 ci l B g₀ w516829 lw w222901 sp sd
  refine ⟨⟨R, (lv r A ϖ s col E 1 0 w (by simp [one_mem]) (by simp)).2.1⟩, ⟨K, γ, α, α * x, f.w841755, f.w894435, f.w774495, f.gb, hψ, ha, a1,
    mul_mem a1 w274113.1, a2, by rw [star_mul', a2, w274113.2, neg_mul], a3, fun σ p => ?_⟩, w041845, fun σ => ⟨⟨_, (w555943 σ).trans (by
      rw [Matrix.smul_mul, Matrix.one_mul])⟩, ?_⟩, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ p.1 i := Finset.prod_pos fun i _ => zpow_pos (w369169.v458770 P pt cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ p.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ p.1 i : ℝ) := by
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, ofReal_prod, ofReal_zpow, cr]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, LT.M.v431237, mul_comm (P.μ σ _)] at u
    obtain ⟨t, e⟩ := K'.w511153 σ
    have y : 0 < -(σ α).im * (-1) ^ n σ * (σ x).re := by
      rw [e x x1]
      rcases v921748.v224196 (σ := K'.s t) (ρ := σ) cm fun b u v => (e b ((hF b).2 ⟨u, v⟩)).symm with y | y
      · rw [y α a1, (hn _ _).1 y]; exact w838305 t
      · rw [y α a1, (hn _ _).2 y, zpow_sub_one₀ (by norm_num), _root_.zpow_neg, ← _root_.inv_zpow]
        simpa using w838305 t
    rw [map_mul, map_mul, v, zpow_add₀ (by norm_num), ← mul_assoc I, re_mul_ofReal]
    refine (mul_pos y u).trans_eq ?_
    simp only [dotProduct, mul_re, mul_im, I_re, I_im, re σ x x1]
    ring
  · refine Q.congr (c := v708981 (w399938 ϱ z J)) (X' := fun σ => I • v201174 fun p : s => 2 * n σ + 1 - 2 * (p.1 ⬝ᵥ P.μ σ))
      (by rw [w399938, two_smul, map_add, map_add, w256543]; exact ((w343542 _).add (w343542 _)).add w555943)
      (fun σ => ?_) σ
    rw [dq, v201174, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add, diagonal_add]
    congr; funext p; simp; ring
  obtain ⟨N, w314287, hN⟩ := w150603 ⟨0, P.w133764.2⟩
  have t := (w369169.w072722 P cm (.refl ℂ)).2.v219263 w.two (fun i => (P.mem i).1) ⟨0, P.w133764.2⟩
  obtain ⟨N', e⟩ := LT.A.w607811 (L := D.L) (e := P.e ⟨0, P.w133764.2⟩) (f := P.f ⟨0, P.w133764.2⟩) rfl
    (t.lie_h_e_smul ℂ) ((t.lie_lie_smul_f ℂ).trans (neg_smul _ _).symm) t.e_ne_zero
  obtain ⟨t₀, u₀⟩ := K.w511153 (.refl ℂ)
  obtain ⟨T, hT⟩ : ∃ T : w427199 D.n ℚ, ∀ x y, (w373212 ϱ x * w373212 ϱ y).trace = x ⬝ᵥ w871141 T *ᵥ y := ⟨of fun i j => (ϱ i * ϱ j).trace, fun x y => by
    simp only [w373212, Finset.sum_mul_sum, trace_sum, dotProduct, mulVec, Finset.mul_sum _ _ (x _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, trace_smul, ← w709852, smul_eq_mul,
      show (w871141 (ϱ i * ϱ j)).trace = w871141 (of fun i j => (ϱ i * ϱ j).trace) i j from (Rat.cast_sum _ _).symm]
    ring⟩
  let M : ℕ := ∑ t, if v921748 E (K.s t).symm (.refl ℂ) then N else 0
  have M0 : 0 < M := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨t₀, Finset.mem_univ _, by
    rwa [if_pos (show v921748 E (K.s t₀).symm (.refl ℂ) from fun b u _ => (K.s t₀).symm_apply_eq.2 (u₀ b u))]⟩
  have b : ∀ x y, toBilin' (w871141 (T - (M / (N' + 4 : ℕ) : ℚ) • w825663 D.L ℚ)) x y =
      (w373212 ϱ x * w373212 ϱ y).trace - (M / (N' + 4 : ℕ) : ℚ) * (x ⬝ᵥ w825663 D.L ℂ *ᵥ y) := fun x y => by
    rw [toBilin'_apply', hT, w491202, sub_mulVec, dotProduct_sub, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec]
    congr; ext; simp [w871141, w825663]
  have li := fun x y => f.ext (w343542 _) (((w343542 x).mul (w343542 y)).v121055 ((w343542 y).mul (w343542 x))) fun σ => w265721 R σ x y
  refine ⟨M / (N' + 4 : ℕ), by positivity, fun x => sub_eq_zero.1 ((b x x).symm.trans (LinearMap.congr_fun (LT.A.v870094 (L := D.L)
    (fun x u v => ?_) P (fun x y => by rw [b, b, trace_mul_comm, w198395]) (fun σ x u => LinearMap.ext fun y => ?_)
    (o := ⟨0, P.w133764.2⟩) ?_ x) x))⟩
  · rw [b, b, LT.A.w532108, LT.A.w532108, li, li, w519622, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm,
      mul_assoc, mul_assoc]
    ring
  · have := congrArg σ (LinearMap.congr_fun u (σ.symm ∘ y))
    rw [toBilin'_apply', ← w374940] at this
    rw [toBilin'_apply']
    simpa only [dotProduct, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, LinearMap.zero_apply,
      map_zero] using! this
  · rw [b, e, LT.A.w532108, f.trace ((w343542 _).mul (w343542 _)), Finset.sum_congr rfl fun t _ => hN (K.s t), Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    simp [M]
end w581521.w441269.S
