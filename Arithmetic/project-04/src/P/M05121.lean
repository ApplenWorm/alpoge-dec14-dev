import P.M66415

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.Core
open w772194 (v506607)

private theorem w067503 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : v506607 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : v506607 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem w711430 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : v506607 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (v506607 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (w067503 hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem w500634 {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : v506607 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (v506607 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (w067503 hΔ).infinite_compl

private theorem w862199 {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (w713276 : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, w617359, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := w713276
  have w399353 : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd w399353 (interior_subset h)
  have w573381 : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, w617359, ?_⟩
    rcases hcover x₁ w617359 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, w003997, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu w573381
  exact interior_subset hyv (interior_subset w003997)

private theorem w384969 (hS : w742713) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : w166840 T n) (hV : V.w169128) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : v506607 n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.v288850 s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, w683248⟩ :=
    w862199 hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, w683248⟩, connectedComponentIn_eq hw⟩

private theorem w149105 (hS : w742713) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : w166840 T n) (hV : V.w169128) {t : v506607 n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.v957260 := by
  obtain ⟨-, w795580, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.v288850 t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, w795580 t ht]

private theorem w443753 (hS : w742713) {T : Type} [TopologicalSpace T] {n : ℕ} (V : w166840 T n)
    (hV : V.w169128) (ξ : v506607 n) : (V.v288850 ξ).ncard ≤ V.v957260 := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.v288850 ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem w566368 {T : Type} [TopologicalSpace T] {n : ℕ} {V : w166840 T n} {Ω' : Set T}
    (w492681 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.w750543 f) : (⟨Ω', V.p, V.Δ⟩ : w166840 T n).w750543 f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨w492681 (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem w896263 {T : Type} [TopologicalSpace T] {n : ℕ} {V : w166840 T n} {Ω' : Set T}
    (w492681 : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.w418478 f) : (⟨Ω', V.p, V.Δ⟩ : w166840 T n).w418478 f := by
  obtain ⟨w938110, a, C, hC⟩ := hf
  exact ⟨w566368 w492681 w938110, a, C, fun x hx => hC x (w492681 hx)⟩

private theorem w064790 {Y X L : Type} {n N r : ℕ} (C : w166840 Y 1) (U : w166840 X n) (pj : L → X)
    (γ : Y → v506607 n) (g : Fin r → L → ℂ) (w867445 : ∀ ξ, (C.v288850 ξ).Finite) (w713593 : ∀ ξ, (C.v288850 ξ).ncard ≤ C.v957260)
    (w383449 : ∀ ξ, ((U.pull pj).v288850 ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).v288850 ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : w166840 {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (w344882 : ∀ w, K.p w = C.p w.1.1.1.1) (w099806 : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.v957260 ≤ N * C.v957260 := by
  classical
  show ⨆ ξ, (K.v288850 ξ).ncard ≤ N * C.v957260
  refine ciSup_le' fun ξ => ?_
  have w793715 : ∀ η, {z ∈ (U.pull pj).v288850 η | ∀ i, g i z = 0}.Finite := fun η =>
    (w383449 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (w867445 ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (w793715 (γ y)).toFinset
  have hS : S.card ≤ N * C.v957260 := by
    calc S.card ≤ ∑ y ∈ (w867445 ξ).toFinset, (({y} : Finset Y) ×ˢ (w793715 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (w867445 ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (w793715 (γ y))]
          exact hN (γ y)
      _ = (w867445 ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.v957260 := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (w867445 ξ)]
          exact w713593 ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨w810307, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := w099806 w w810307
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (v506607 1))
      rw [← w344882]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (v506607 n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem w093591 (hS : w742713) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : w166840 T n) (hV : V.w169128) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.w750543 (G i))
    (w713276 : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy w312585 using w713276
  have : Countable (V.v288850 s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have w532567 : ∀ w : V.v288850 s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have w329077 : w166840.w712291 (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : w166840 T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ w329077.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (w566368 (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, w312585 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.v288850 s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, w860779⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := w384969 hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, w860779 _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null w532567)

theorem w149063 : w289419 := by
  intro hL w397415 w636541 w941219 w252588 w477208 n N X _ A U I hU w790653 w926984
  obtain ⟨Y, _, C, γ, i₀, w553929, w056674, w418518, hγ⟩ := w941219 n I U.Δ w926984
  have hC : C.w169128 := w553929.1
  have hbase : IsConnected {s : v506607 1 | MvPolynomial.eval s C.Δ ≠ 0} := w711430 hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.v372544 (w616531 γ (U.Ω.domRestrict U.p)) U.v957260 :=
    (w252588 1 U.v957260 Y U.Ω (v506607 n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} w056674
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => w149105 hL.w793227 U hU ht
  have w712256 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (w616531 γ (U.Ω.domRestrict U.p)) with w553469
  have hC₁ : C₁.w169128 := w712256.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have w693273 : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have w193317 : ∀ l, C₁.w418478 fun z => U.p (ι₁ z) l := fun l => by
    have := w712256.2.2.2.1 _ (w418518 l)
    convert this using 2 with z
    exact congrFun (w693273 z) l
  have w000881 : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.v288850 s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (w616531 ι₁ (A.proj j))).Ω,
        N * C.v957260 < (((C₁.comp w₁).pull (w616531 ι₁ (A.proj j))).comp z).v957260 := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).w712291 := (hL.w793227 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine w477208 n (N * C.v957260) X _ A U (C₁.comp w₁) ι₁ w790653 hK hι₁ (fun z _ => z.1.2.2)
      (fun l => w896263 (connectedComponentIn_subset _ _) (w193317 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := w862199 hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (w500634 hC.1).nontrivial
    obtain ⟨w276667, hza, rfl⟩ := hsurj ha
    obtain ⟨w965372, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ w276667.1.1).1
    have e₂ := (hγ w965372.1.1).1
    rw [← w693273, hξ w276667 hza] at e₁
    rw [← w693273, hξ w965372 hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [w000881] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have w527049 := (w397415 X A j).2.1 n U
  have hπ₂ : C₁.v372544 (w616531 ι₁ (A.proj j)) (A.N j).index :=
    (w252588 1 _ _ (A.v752461 j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) w527049.1).2 w527049.2
  have w200832 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (w616531 ι₁ (A.proj j)) with w971521
  have hC₂ : C₂.w169128 := w200832.1
  have w141772 : (U.pull (A.proj j)).w169128 := (hL.cover n X _ U _ _ hU w527049).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.v752461 j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have w723505 : ∀ i, C₂.w418478 (G i) := by
    intro i
    have w691869 := (w636541 n (A.v752461 j) (U.pull (A.proj j)) w141772).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := w200832.2.2.2.1 _ (w193317 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact w691869.2.1 (g i) (hg i)
  by_cases w264725 : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := w264725
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      w384969 hL.w793227 C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (w616531 ι₁ (A.proj j))).Ω := by
      show w616531 ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (w064790 C U (A.proj j) γ g hC.2.2.2 (w443753 hL.w793227 C hC)
      w141772.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at w264725
    have w532567 := w093591 hL.w793227 C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (w723505 i).1) w264725
    have hsub : {s : v506607 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        w862199 hC.2.2.1 hC.2.1 hbase.isPreconnected w553929.2.nonempty hs
      obtain ⟨z, hz, w333658⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have w453528 : A.proj j z ∈ U.Ω := hz.1
      have w042980 : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, w453528⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, w453528⟩), w042980⟩, z), rfl⟩, ⟨hy, w333658⟩, rfl⟩
    have hpos : 0 < volume {s : v506607 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub w532567) hpos.ne'

end w439130.w705092.Core
