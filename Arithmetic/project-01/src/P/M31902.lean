import P.M93984
import P.M90541
import P.M26928
import P.M26507
import P.M85387
set_option autoImplicit false

noncomputable section
namespace w675311.B
open MvPolynomial w341306 Set IntermediateField
namespace w182288

theorem w514042 {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → v288669 N A) (P) : w236494 (w910061 f G) P = f (w236494 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [w236494, w910061, coeff_map] : w236494 (w910061 f G) = f.comp (w236494 G)) P

variable (o : w639336) {N n d p : ℕ} {K E Ω R R₀ R' J ι : Type} [Field K] [Field E] [Field Ω] [Field R] [Field R₀] [Field R'] [Fintype J]
include o
theorem up {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {G : J → v288669 N A} (h : w128340 n d 0 0 G) : w128340 n d 0 0 (w910061 ψ G) :=
  ((o.gen N A J G).2.2.2 B ψ).2.2.2 n d 0 0 h

theorem v924429 [CharZero K] [Algebra K Ω] [Algebra K R] [Algebra Ω R'] {j : R →+* R'} (w526082 : w070328 (algebraMap K Ω) j) (f : w803620.v021549 Ω R')
    (h : GT.w909576 K R) : GT.w909576 Ω R' := by
  let _ := ((algebraMap Ω R').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω R' := .of_algebraMap_eq fun _ => rfl
  exact o.sub K Ω R' R ⟨j, w526082.1⟩ h f ⟨fun a => isAlgebraic_algebraMap (⟨a, w526082.2.1.ge mem_top⟩ : adjoin Ω (range j))⟩

theorem w910270 (sp : Spec) [CharZero E] [IsAlgClosed E] [Algebra E Ω] [Algebra E R₀] [Algebra Ω R'] {j : R₀ →+* R'} (fg : w803620.v021549 E R₀)
    (w526082 : w070328 (algebraMap E Ω) j) {G : J → v288669 N Ω} (w002935 : w128340 n d 0 0 G) {x : Fin N → R'} {l : Fin N} (xl : x l = 1)
    (top : adjoin Ω (range x) = ⊤) (on : ∀ i, aeval x (G i) = 0) : ∃ T : Set Ω, T.Finite ∧ ∀ (B : Subalgebra E Ω) (G₀ : J → v288669 N B),
      T ⊆ B → w910061 (B.val : B →+* Ω) G₀ = G → ∀ σ : B →ₐ[E] E, ∃ x' : Fin N → R₀,
        w128340 n d 0 0 (w910061 (σ : B →+* E) G₀) ∧ w037192 (w910061 (σ : B →+* E) G₀) x' := by
  obtain ⟨T₁, f1, h1⟩ := sp E Ω R₀ R' j fg w526082 (Fin N) Unit x (fun _ => univ) fun _ => image_univ.symm ▸ top
  obtain ⟨T₂, f2, h2⟩ := o.w780749 N n d 0 0 Ω J G w002935
  refine ⟨T₁ ∪ T₂, f1.union f2, ?_⟩
  rintro B G₀ h rfl σ
  obtain ⟨x', a, b⟩ := h1 B σ (subset_union_left.trans h)
  have e : x' l = 1 := by
    have := b (X l - 1) (by rw [eval₂_sub, eval₂_X, eval₂_one, xl, sub_self])
    rwa [eval₂_sub, eval₂_X, eval₂_one, sub_eq_zero] at this
  refine ⟨x', up o _ (h2 B _ G₀ Subtype.val_injective (fun z m => ⟨⟨z, h (.inr m)⟩, rfl⟩) rfl),
    ((o.gen N E J _).1 R₀ _ x').1.2 ⟨Function.ne_iff.2 ⟨l, e.trans_ne one_ne_zero⟩, fun i => (eval₂_map (σ : B →+* E) x' _ (G₀ i)).trans
      (b _ ((eval₂_map (B.val : B →+* Ω) x _ (G₀ i)).symm.trans (on i)))⟩,
    top_unique ((a ()).ge.trans (adjoin.mono _ _ _ ?_))⟩
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, l, by rw [e, div_one]⟩

theorem v044035 (w221971 : w451000) (sp : Spec) (w726233 : v717220) (w398810 : w353198) (ci : w884158) (pu : v517067) (gc : w668506) (w415444 : w848932)
    [CharZero K] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra K R] [Algebra Ω R'] [Finite ι] [inst : Algebra ℚ Ω]
    (ld : ∀ (O : ValuationSubring Ω) (y : Ω), Over ℚ O → ∃ (q : ℕ) (z : Fin q → K) (c : Fin q → Ω), (∀ i, z i ≠ 0 ∧ c i ∈ O) ∧
      ∀ D : Derivation ℚ Ω Ω, D y / y = ∑ i, c i * (D (algebraMap K Ω (z i)) / algebraMap K Ω (z i)))
    {y : ι → K} {G : J → v288669 N K} {x : Fin N → R} {j : R →+* R'} (top : adjoin ℚ (range y) = ⊤) (w002935 : w128340 n d 0 0 G) (pt : w037192 G x)
    (tr : Algebra.trdeg K R = n) (g : GT.w909576 K R) (w526082 : w070328 (algebraMap K Ω) j) {τ : Fin p → K} (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (w309973 : w995979 n R' (algebraMap K Ω ∘ τ)) (le : w533583 n p Ω R') :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → Ω), π ≠ 0 ∧ ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) →
      w252939 ℚ O {z | (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ w206144 (N - (n + 1)) (O.comap (algebraMap K Ω)) G →
        (O.comap (algebraMap K Ω)).valuation z = 1} τ π := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  obtain ⟨E, τ', _, hE, tb, w353366⟩ := w884758 (τ := algebraMap K Ω ∘ τ) (ind.map' (f := IsScalarTower.toAlgHom ℚ K Ω) (algebraMap K Ω).injective)
  obtain ⟨l₀, n0⟩ := Function.ne_iff.1 pt.1.1
  have t1 := w902116 w526082.1 w526082.2.1 (w778720.w225675 n0 pt.2)
  have w069996 := w526082.2.2.trans tr
  obtain ⟨R₀, _, _, j₀, fg, w216361, -, g₀⟩ := w398810 n p E Ω R' τ' w069996 (w353366.symm ▸ w309973)
  obtain ⟨T₁, f1, h1⟩ := w910270 o sp fg w216361 (up o (algebraMap K Ω) w002935) (l := l₀) ((congrArg j (inv_mul_cancel₀ n0)).trans (map_one j)) t1
    fun i => by
      have := congrArg j ((w778720.w443571 (w002935.1 i) (x l₀)⁻¹ x).trans (mul_eq_zero_of_right _ (show aeval x (G i) = 0 from pt.1.2 (G i) (Ideal.subset_span ⟨i, rfl⟩))))
      rw [map_zero, aeval_def, eval₂_comp_left, show j.comp (algebraMap K R) = (algebraMap Ω R').comp (algebraMap K Ω) from
        RingHom.ext w526082.1] at this
      exact (eval₂_map (algebraMap K Ω) _ (algebraMap Ω R') (G i)).trans this
  obtain ⟨e⟩ := w221971 N (N - (n + 1)) d J
  obtain ⟨C, w464974, c1, c2⟩ := w162210 G
  obtain ⟨T, hT⟩ : ∃ T : Fin e.t → Set K, ∀ l, T l = {w236494 G (e.φ l), (w236494 G (e.φ l))⁻¹} ∪ (range y ∪ C) := ⟨_, fun _ => rfl⟩
  have w298886 : ∀ l, (T l).Finite := fun l => by
    rw [hT]
    exact (toFinite _).union ((finite_range y).union w464974)
  have w568198 : ∀ l, adjoin ℚ (T l) = ⊤ := fun l => top_unique (top.ge.trans (adjoin.mono _ _ _ fun z m => (hT l).ge (.inr (.inl m))))
  obtain ⟨B, w953869, hB, ⟨σ₀⟩⟩ := ring E (f1.union ((w464974.union (finite_iUnion w298886)).image (algebraMap K Ω)))
  choose G₀ hG using fun i => v105279 (B.val : B →+* Ω) (w910061 (algebraMap K Ω) G i)
    fun α => ⟨⟨_, hB (.inr ⟨_, .inl (c1 i α), rfl⟩)⟩, (coeff_map (algebraMap K Ω) (G i) α).symm⟩
  replace hG : w910061 (B.val : B →+* Ω) G₀ = w910061 (algebraMap K Ω) G := _root_.funext hG
  obtain ⟨s, hs⟩ : ∃ s : ∀ l, T l → B, ∀ l c, (s l c : Ω) = algebraMap K Ω c :=
    ⟨fun l c => ⟨_, hB (.inr ⟨c, .inr (mem_iUnion.2 ⟨l, c.2⟩), rfl⟩)⟩, fun _ _ => rfl⟩
  choose q P A z D hA w511153 using fun l => gc ℚ K (T l) (w298886 l) (w568198 l)
  choose D' hD using fun l ν b => ((o.w643805 ℚ Ω).2.2 K).1 (D l ν b)
  choose r φ hφ using fun l ν =>
    haveI := w348245 (w568198 l) (hA l ν).2.1
    haveI := (w298886 l).to_subtype
    pu K Ω p τ E ((congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite (finite_range y))) ind hE (Fin (P l)) (A l ν) (z l ν) (D l ν) (D' l ν) B (T l) (s l) (hA l ν).1 w953869
      (hA l ν).2.2.1 (fun b => ((hA l ν).2.2.2 b).2.2) (hD l ν) fun c => ⟨c, (hA l ν).2.1 c.2, (hs l c).symm⟩
  choose x' hx using h1 B G₀ (subset_union_left.trans hB) hG
  obtain ⟨σ, hσ⟩ : ∃ σ : Option (Σ l ν, Fin (r l ν)) → B →ₐ[E] E, ∀ l ν h, σ (some ⟨l, ν, h⟩) = φ l ν h :=
    ⟨fun a => a.elim σ₀ fun u => φ u.1 u.2.1 u.2.2, fun _ _ _ => rfl⟩
  obtain ⟨m, π, w837908, core⟩ := ci N n d p E Ω R₀ J _ τ' (fun h => w910061 (σ h : B →+* E) G₀) (fun h => x' (σ h)) p0 (w909611 _ _ tb)
    (w216361.2.2.symm.trans w069996) (g₀ (v924429 o w526082 ((congrArg IntermediateField.FG t1).mp (fg_adjoin_of_finite (finite_range _))) g)) ((w726233 E Ω R₀ R' j₀ fg w216361 n p).1.2 le)
    fun h => hx (σ h)
  have e1 : ∀ a, algebraMap E Ω (τ' a) = algebraMap K Ω (τ a) := congrFun w353366
  have e2 : ∀ i, algebraMap E Ω (v122109 τ' i) = algebraMap K Ω (v122109 τ i) := fun i => by
    rw [← w000506.w292640, ← w000506.w292640]
    exact congrArg (v122109 · i) w353366
  simp only [e1, e2] at core
  have w628036 : ∀ O : ValuationSubring Ω, Over ℚ (O.comap (algebraMap K Ω)) → Over ℚ O := fun O h a => by
    rw [IsScalarTower.algebraMap_apply ℚ K Ω]
    exact h a
  refine ⟨m, π, w837908, fun O hO => ?_⟩
  by_cases h : (∀ i, y i ∈ O.comap (algebraMap K Ω)) ∧ w206144 (N - (n + 1)) (O.comap (algebraMap K Ω)) G
  · obtain ⟨w456038, l, w475049⟩ := (e.good K _ G w002935.1).1 h.2
    obtain ⟨w475049, w303567, w824431⟩ := w493630.w654060.1 w475049
    obtain ⟨ν, hν⟩ := w511153 l _ hO ((hT l).le.trans (union_subset (pair_subset w303567 w824431) (union_subset (range_subset_iff.2 h.1) (c2 _ w456038))))
    obtain ⟨-, -, a1, a2⟩ := hA l ν
    refine w415444 K Ω p m _ O _ τ π _ _ ind a1 (fun i => ⟨fun _ => w493630.w654060.2 ⟨a1.tb.1.ne_zero i, hν (a2 i).1, hν (a2 i).2.1⟩, hν (a2 i).1⟩)
      fun i I => hφ l ν _ (fun O₂ u w747348 w583709 => ?_) O (image_subset_iff.2 hν)
    have cf : ∀ i α, ∃ c, algebraMap E Ω ((w910061 (φ l ν u : B →+* E) G₀ i).coeff α) = (φ l ν u (s l c) : Ω) := fun i α =>
      ⟨⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩, congrArg Subtype.val ((coeff_map (φ l ν u : B →+* E) (G₀ i) α).trans (congrArg (φ l ν u) (Subtype.ext
        ((((coeff_map (B.val : B →+* Ω) (G₀ i) α).symm.trans (congrArg (fun H : J → v288669 N Ω => (H i).coeff α) hG)).trans
          (coeff_map (algebraMap K Ω) (G i) α)).trans (hs l ⟨_, (hT l).ge (.inr (.inr (c1 i α)))⟩).symm))))⟩
    have := (core O₂ (w628036 O₂ fun a => w747348 ⟨_, (A l ν).algebraMap_mem a, rfl⟩)).2 (some ⟨l, ν, u⟩) (fun t => D' l ν (I t))
    rw [hσ] at this
    simp only [hD] at this
    refine this ((e.good Ω O₂ (w910061 (algebraMap E Ω) (w910061 (φ l ν u : B →+* E) G₀)) fun i => ((hx _).1.1 i).map _).2 ⟨fun i α => (cf i α).elim fun c w => ?_, l, ?_⟩)
      (fun t i α => (cf i α).elim fun c w => by rw [w]; exact (w583709 c).2 (I t)) i
    · exact mem_of_eq_of_mem ((coeff_map (algebraMap E Ω) _ α).trans w) (show _ ∈ (O₂ : Set Ω) from (w583709 c).1)
    obtain ⟨c, c', d1, d2⟩ : ∃ c c' : T l, c.1 = w236494 G (e.φ l) ∧ c'.1 = (w236494 G (e.φ l))⁻¹ :=
      ⟨⟨_, (hT l).ge (.inl (.inl rfl))⟩, ⟨_, (hT l).ge (.inl (.inr rfl))⟩, rfl, rfl⟩
    have w247127 : w236494 G₀ (e.φ l) = s l c := Subtype.ext (by
      rw [hs, d1, ← w514042, ← hG, w514042]
      rfl)
    have w187560 : s l c * s l c' = 1 := Subtype.ext (by
      rw [Subalgebra.coe_mul, hs, hs, d1, d2, ← map_mul, mul_inv_cancel₀ w475049, map_one]
      rfl)
    have w850106 : (φ l ν u (s l c) : Ω) * φ l ν u (s l c') = 1 :=
      congrArg Subtype.val ((map_mul (φ l ν u) _ _).symm.trans ((congrArg (φ l ν u) w187560).trans (map_one (φ l ν u))))
    rw [w514042, w514042, w247127]
    exact w493630.w654060.2 ⟨left_ne_zero_of_mul_eq_one w850106, (w583709 c).1,
      mem_of_eq_of_mem (inv_eq_of_mul_eq_one_right w850106) (show _ ∈ (O₂ : Set Ω) from (w583709 c').1)⟩
  · obtain ⟨⟨v, M, M', v1, v2, v3⟩, -⟩ := core O (w628036 O hO)
    choose q' z c c1 w915672 using fun b => ld O (v b) (w628036 O hO)
    refine w316318.w757469 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun u => absurd u h⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (w915672 b D)).trans (w000506.w654244 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O.zero_mem
end w182288

theorem w244796 : w639336 → w451000 → Spec → v717220 → w353198 → w545488 → w884158 → v517067 → w668506 → w848932 → w557887 := by
  intro o w221971 sp w726233 w398810 w097175 ci pu gc w415444 N n d K R R' J ι _ _ _ _ _ _ _ _ y G x j top w002935 pt tr ge g w526082
  obtain ⟨p, τ, ind, w309973, le⟩ := w097175 n K R R' j (w778720.v704198 pt.2) ge tr w526082
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), w309973, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : v122109 τ i = 1 := Fin.cases (motive := fun i => v122109 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold w668941
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  obtain ⟨m, π, w837908, h⟩ := w182288.v044035 o w221971 sp w726233 w398810 ci pu gc w415444 (inst := AlgebraicClosure.instAlgebra K) (o.w316949 ℚ K)
    top w002935 pt tr g w526082 p0 ind w309973 le
  obtain ⟨r, f, w085608, hn⟩ := o.w672046 ℚ K p m τ π w837908
  refine ⟨p, r, τ, f, ind, w085608, w309973, fun O w628036 => hn O _ ?_⟩
  rintro O' rfl
  exact h O' w628036

end w675311.B
