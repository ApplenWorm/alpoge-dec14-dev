import P.M39974
import P.M03163

noncomputable section

namespace w439130.w893729.v240138

open w902588 w848704 Scheme IsLocalRing
open scoped Classical TensorProduct

section

variable {E K : Type} [Field E] [Field K] [Algebra E K] {Q : ValuationSubring E} {V : ValuationSubring K} {x : K}

theorem w021514 (h : Scheme.w652623 Q V) {c : Q} : residue Q c = 0 ↔ algebraMap E K c ∈ V.nonunits := by
  rw [residue_eq_zero_iff, w096829 h, ValuationSubring.coe_mem_nonunits_iff]

theorem w007417 (h : Scheme.w652623 Q V) {c d : Q} (k : x - algebraMap E K c ∈ V.nonunits)
    (l : x - algebraMap E K d ∈ V.nonunits) : residue Q c = residue Q d := by
  rw [← sub_eq_zero, ← map_sub, w021514 h, AddSubgroupClass.coe_sub, map_sub]
  exact sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k

theorem w472901.up {A B : Set E} (h : w472901 A B) {S : Subring K} (hA : ∀ a ∈ A, algebraMap E K a ∈ V)
    (hB : ∀ a ∈ B, algebraMap E K a ∈ V) (hS : v795985 V S) (k : ∀ a ∈ B, algebraMap E K a ∈ S) :
    ∀ a ∈ A, algebraMap E K a ∈ S := fun a ha => by
  obtain ⟨s, s1, s2, w624511⟩ := h (V.comap (algebraMap E K)) hA hB a ha
  replace s2 : algebraMap E K s ∉ V.nonunits := mt (w096829 fun _ => Iff.rfl).1 s2
  have := mul_mem (hS _ (k s s1) s2) (k _ w624511)
  rwa [map_mul, inv_mul_cancel_left₀ (w575281 s2).1] at this

def flat (V : ValuationSubring K) (D : Derivation E K K) : Subring K where
  carrier := {z | z ∈ V ∧ D z ∈ V.nonunits}
  mul_mem' a b := ⟨mul_mem a.1 b.1, D.leibniz _ _ ▸ add_mem (w047662 a.1 b.2) (w047662 b.1 a.2)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, map_add D _ _ ▸ add_mem a.2 b.2⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' a := ⟨neg_mem a.1, map_neg D _ ▸ neg_mem a.2⟩

theorem w761435 (D : Derivation E K K) : v795985 V (flat V D) := fun s a b =>
  ⟨(w575281 b).2, D.leibniz_inv s ▸ w047662 (neg_mem (pow_mem (w575281 b).2 2)) a.2⟩

end

structure w300491 {F K₀ : Type} (K : Type) [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra K₀ K] [Algebra w687479 K]
    {O : ValuationSubring F} {n : ℕ} (B : Fin n → Subalgebra O K₀) (Q : ValuationSubring w687479) where
  i : Fin n
  P : w877358 w687479 K
  π : B i →+* Q
  h : ∀ b : B i, algebraMap K₀ K b - algebraMap w687479 K (π b) ∈ P.R.nonunits

theorem v537254 : w228006 := by
  intro hS hL w456816 sc F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι n B θ δ S N G g hG hg r i e he w713276
  replace w456816 := fun j => w456816 F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  replace sc := fun j => sc F K₀ hK K X d hadj hx hd O Q ι hO hQ hι (B j) (θ j) (S.patch j)
  have w744003 := ((v975481 hS hL).w647993 F K₀ hK K X d hadj hx hd 2).1
  let φ := algebraMap K₀ K
  let c := algebraMap w687479 K
  let A (j : Fin n) := ring K (B j : Set K₀) Q
  have w731930 : ∀ a, φ (algebraMap F K₀ a) = c (algebraMap F w687479 a) := fun a =>
    (IsScalarTower.algebraMap_apply F K₀ K a).symm.trans (IsScalarTower.algebraMap_apply F w687479 K a)
  have w734432 : ∀ j, ∀ b ∈ B j, φ b ∈ A j := fun j b k => Subring.subset_closure (.inl ⟨b, k, rfl⟩)
  have mQ : ∀ j, ∀ a ∈ Q, c a ∈ A j := fun j b k => Subring.subset_closure (.inr ⟨b, k, rfl⟩)
  have le : ∀ j (T : Subring K), (∀ b ∈ B j, φ b ∈ T) → (∀ a ∈ Q, c a ∈ T) → A j ≤ T := fun j T a b =>
    Subring.closure_le.2 (Set.union_subset (fun _ ⟨x, k, e⟩ => e ▸ a x k) fun _ ⟨x, k, e⟩ => e ▸ b x k)
  have w085426 : ∀ W : ValuationSubring K, Scheme.w652623 Q W → Scheme.w652623 O (W.comap φ) := fun W h a =>
    (show φ _ ∈ W ↔ _ from w731930 a ▸ h _).trans (hQ a)
  have cm : ∀ (W : ValuationSubring K) a, φ a ∈ W.nonunits ↔ a ∈ (W.comap φ).nonunits := fun W a =>
    w096829 fun _ => Iff.rfl
  have t0 : ∀ j, φ (θ j) ≠ 0 := fun j => (map_ne_zero φ).2 (S.patch j).ne
  have w537560 : ∀ i j (W : ValuationSubring K) T, (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → v795985 W T → A j ≤ T → A i ≤ T :=
    fun i j W T a b s k => le i T ((S.w537560 i j).1.up (fun x l => a (w734432 i x l)) (fun x l => b (w734432 j x l)) s
      fun x l => k (w734432 j x l)) fun x l => k (mQ j x l)
  have ratio : ∀ i j (W : ValuationSubring K), (A i : Set K) ⊆ W → (A j : Set K) ⊆ W → φ (θ i) / φ (θ j) ∈ W :=
    fun i j W a b => map_div₀ φ _ _ ▸ (S.w537560 i j).2 (W.comap φ) (fun x l => a (w734432 i x l)) fun x l => b (w734432 j x l)
  have w107538 : ∀ j (b : B j), X.D (φ b) / φ (θ j) = φ (δ j b) := fun j b => by rw [S.w107538, map_div₀, hd]
  have gen : ∀ j (P : w877358 w687479 K), (A j : Set K) ⊆ P.R → (∃ b : B j, φ (δ j b) ∉ P.R.nonunits) ∧
      P.v121985 (φ (θ j)) = -X.K P := fun j P h => by
    have o : w285463.Over F (P.R.comap φ) := fun a => show φ _ ∈ P.R from w731930 a ▸ P.w329091 _
    have h' : (B j : Set K₀) ⊆ P.R.comap φ := fun x l => h (w734432 j x l)
    obtain ⟨b, w747348, w583709⟩ := S.gen j _ o h'
    rw [← cm, map_div₀, ← hd] at w583709
    refine ⟨⟨⟨b, w747348⟩, w107538 j _ ▸ w583709⟩, ?_⟩
    obtain ⟨z, D, w617143, -, w020316, w209388, w574720, w251368⟩ := v901826 hL X P
    have sp := w165256.v361618 hS hK hadj
    have := (hS.w012388 F K₀ w687479 K hK w165256.w562553 hadj).1
    obtain ⟨y, w223984, y2, w501625⟩ := w165256.v066753 (F := F) hL sp X hx P (fun k => P.ne_top (eq_top_iff.2 fun a _ =>
      Submodule.span_induction (fun _ ⟨x, e⟩ => e ▸ (k.ge trivial : x ∈ P.R.comap φ)) (zero_mem _) (fun _ _ _ _ => add_mem)
        (fun a y _ l => Algebra.smul_def a y ▸ mul_mem (P.w329091 a) l) (sp a))) w617143 D w020316
    have l : φ _ ∈ P.R := (S.patch j).loc _ o h' y w223984
    rw [map_div₀, ← hd, w209388, hL.w130204, P.w428718 (div_ne_zero (mul_ne_zero w574720 y2) (t0 j)),
      P.w620740 hL.w633397 (mul_ne_zero w574720 y2) (t0 j), hL.w633397 _ _ _ _ _ w574720 y2] at l
    rw [w209388, mul_comm, mul_div_assoc] at w583709
    have := mt (w047662 (w165256.w083082 hL P w617143 D w020316 _ (h' w747348))) w583709
    rw [← w520859 hL, P.w428718 (div_ne_zero w574720 (t0 j)), P.w620740 hL.w633397 w574720 (t0 j)] at this
    omega
  let _ : Algebra O Q := ι.toAlgebra
  have w035625 : ∀ j (a : O), φ (algebraMap O (B j) a) = c (ι a) := fun j a => (w731930 a).trans (congrArg c (hι a).symm)
  let μ (j : Fin n) : Q ⊗[O] B j →ₐ[O] K := Algebra.TensorProduct.productMap
    { c.comp Q.subtype with commutes' := fun a => (congrArg c (hι a)).trans (IsScalarTower.algebraMap_apply F _ K a).symm }
    { φ.comp (B j).val.toRingHom with commutes' := fun a => (IsScalarTower.algebraMap_apply F K₀ K a).symm }
  have w844720 : ∀ j (a : Q) (b : B j), μ j (a ⊗ₜ b) = c a * φ b := fun _ _ _ => rfl
  have w110329 : ∀ j, Function.Injective (μ j) := fun j => (injective_iff_map_eq_zero _).2 fun τ h => by
    obtain ⟨k, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq τ
    simpa [TensorProduct.smul_tmul'] using (sc j).2 _ (TensorProduct.mk O Q (B j) 1).toAddMonoidHom
      (fun a b => (TensorProduct.tmul_smul a 1 b).trans (algebraMap_smul Q a _).symm) k a b
      (by simpa only [map_sum, w844720, Algebra.smul_def] using h)
  have μs : ∀ j, ∀ a ∈ A j, ∃ τ, μ j τ = a := fun j => le j (μ j).toRingHom.range
    (fun b k => ⟨1 ⊗ₜ ⟨b, k⟩, by simpa using w844720 j 1 ⟨b, k⟩⟩) fun a k => ⟨⟨a, k⟩ ⊗ₜ 1, by simpa using w844720 j ⟨a, k⟩ 1⟩
  choose V hV using fun P : w877358 w687479 K => w286415 Q P.w329091 fun a k =>
    ⟨_, (w520859 hL ..).1 (P.w086193 hL.w701526 ((hL.w130204 ..).1 k))⟩
  have on : ∀ p : w300491 K B Q, (A p.i : Set K) ⊆ V p.P := fun p => le p.i (V p.P).toSubring
    (fun b k => ((hV _).mem _).2 ⟨_, (p.π _).2, p.h ⟨b, k⟩⟩) fun a => ((hV _).v834982 a).2
  have w937026 := fun (p : w300491 K B Q) b => w403997 (hV _).le (p.h b)
  have pt : ∀ j (e : B j →+* ResidueField Q), (∀ a, e (algebraMap O _ a) = residue Q (ι a)) → ∃ P π h,
      ∀ b, residue Q ((⟨j, P, π, h⟩ : w300491 K B Q).π b) = e b := fun j e k =>
    have ⟨P, π, h⟩ := w456816 j e k
    ⟨P, π, fun b => (h b).2.1 ▸ (w520859 hL ..).1 (P.w086193 hL.w701526 (h b).1), fun b => (h b).2.2⟩
  choose P π hπ hr using fun l => pt (i l) (e l) (he l).1
  have w118672 : ∀ p p' : w300491 K B Q, (∃ j, A j ≤ w305471 Q (V p.P) (V p'.P)) → (A p.i : Set K) ⊆ V p'.P ∧
      ∀ b : B p.i, φ b - c (p.π b) ∈ (V p'.P).nonunits := fun p p' ⟨j, k⟩ =>
    have l := w537560 p.i j _ _ (on p) (fun x l => (k l).1) (w811776 (hV _).v834982 (hV _).v834982) k
    ⟨fun x k => (l k).2.1, fun b => have ⟨_, _, _, _, u, v⟩ := l (w734432 _ b b.2)
      move (hV _).v834982 (hV _).v834982 (w937026 p b) u v⟩
  by_contra dep
  obtain ⟨κ, _, p, a, w560302, rel, ⟨q₀, unit⟩, node⟩ := v918387 (fun (p : w300491 K B Q) j => p.π (g p.i j))
    (fun p p' => ∃ j, A j ≤ w305471 Q (V p.P) (V p'.P)) (fun p p' k => ⟨k.imp fun j k x l =>
      have ⟨a, b, c, d, e, f⟩ := k l; ⟨b, a, c, d, f, e⟩, by
      obtain ⟨w456038, w475049⟩ := w118672 p p' k
      have u0 := ratio _ _ _ (on p') w456038
      obtain ⟨-, -, u, u1, w780697, -⟩ := (hV _).w305471 u0
      refine ⟨residue Q (⟨u, u1⟩ * ⟨u, u1⟩), fun j => (w007417 (hV _).v834982 (w475049 _) ?_).trans (map_mul _ _ _)⟩
      convert w521211 (mul_mem u0 u0) (on p' (w734432 _ _ (g _ j).2)) (w521211 u0 u0 w780697 w780697) (w937026 p' _) using 2
      · have := t0 p'.i
        simp only [hg, map_div₀, map_pow]
        field_simp
      · simp⟩) (fun a j ha => by
      have := (w054894 F O hO).1
      have lo : ∀ x ∈ maximalIdeal O, ι x ∈ maximalIdeal Q := fun x n =>
        Q.coe_mem_nonunits_iff.1 (hι x ▸ (w096829 hQ).2 (O.coe_mem_nonunits_iff.2 n))
      have : IsLocalHom (algebraMap O Q) := ⟨fun x k => by_contra fun n => lo x n k⟩
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have w837908 : (ϖ : F) ≠ 0 := fun e => hϖ.ne_zero (Subtype.ext e)
      obtain ⟨i, hi⟩ : ∃ i, ∀ u ∈ maximalIdeal Q, ¬u ⊗ₜ[O] (1 : B i) ∣ ∑ l, a l ⊗ₜ[O] g i l := by
        by_contra! h
        choose u u1 w780697 using h
        obtain ⟨v, w573381⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.finite_range u))).principal
        obtain ⟨y, w223984, y2⟩ := w181944.v105279 hϖ.maximalIdeal_eq (Submodule.span_le.2 (Set.range_subset_iff.2 u1)
          (w573381.ge (Submodule.mem_span_singleton_self v))) a j ha
        have h1 := (hG.2.2 fun l => y l / ϖ).2 (fun i => ?_) j
        · refine hϖ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
          rwa [show (⟨_, h1⟩ * ϖ : O) = y j from Subtype.ext (div_mul_cancel₀ _ w837908)]
        obtain ⟨b, hb⟩ := y2 (B i) (g i) (Ideal.mem_span_singleton.2 ((map_dvd Algebra.TensorProduct.includeLeftRingHom
          (Ideal.mem_span_singleton.1 (w573381.le (Submodule.subset_span ⟨i, rfl⟩)))).trans (w780697 i)))
        have h2 : ∑ l, (y l : F) • (g i l : K₀) = (ϖ : F) • (b : K₀) := (map_sum (B i).val _ _).symm.trans
          (congrArg (B i).val hb)
        have h3 : (∑ l, ((y l : F) / ϖ) • G l) / θ i ^ 2 = b := by
          rw [← inv_smul_smul₀ w837908 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul, hg]
        exact h3 ▸ b.2
      obtain ⟨W, w247127, w187560⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (B i).toSubring)
        (.span {algebraMap O (B i) ϖ}) fun k => hi _ (lo ϖ hϖ.not_isUnit) (IsUnit.dvd (by
          have : IsUnit (algebraMap O (B i) ϖ) := Ideal.span_singleton_eq_top.1 k
          have := this.map (Algebra.TensorProduct.includeRight (R := O) (A := Q))
          rwa [AlgHom.commutes] at this))
      have h0 : μ i (∑ l, a l ⊗ₜ[O] g i l) ∈ A i := by
        rw [map_sum]
        exact sum_mem fun l _ => mul_mem (mQ i _ (a l).2) (w734432 i _ (g i l).2)
      obtain ⟨k, w456038, ⟨ε, w873955, w636152⟩, -⟩ := (sc i).1 ⟨W, fun x => ⟨fun l => by_contra fun n => by
          have n' := O.inv_mem_nonunits_iff.2 (.inr n)
          obtain ⟨y, e⟩ := Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq.le ((O.coe_mem_nonunits_iff
            (a := ⟨_, O.nonunits_subset n'⟩)).1 n'))
          have := w047662 (mul_mem l (w247127 ((B i).algebraMap_mem y))) (w187560 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
          change algebraMap F K₀ x * algebraMap F K₀ y * algebraMap F K₀ ϖ ∈ _ at this
          rw [mul_assoc, ← map_mul, ← map_mul, show (y : F) * ϖ = x⁻¹ from congrArg Subtype.val e,
            mul_inv_cancel₀ fun e : x = 0 => n (e ▸ zero_mem O), map_one] at this
          exact w710301 this, fun l => w247127 ((B i).algebraMap_mem ⟨x, l⟩)⟩, w247127⟩ _
        (fun k => hi 0 (zero_mem _) (by rw [w110329 i (k.trans (map_zero _).symm)]; exact dvd_zero _)) fun P h => (hL.w130204 ..).1
          (le i P.R.toSubring (fun b k => (hL.w130204 ..).2 (h b k)) (fun a _ => P.w329091 a) h0)
      have hk : k ∈ Q := by_contra fun n => by
        have n' := Q.inv_mem_nonunits_iff.2 (.inr n)
        obtain ⟨τ, e⟩ := μs i _ w456038
        refine hi ⟨_, Q.nonunits_subset n'⟩ (Q.coe_mem_nonunits_iff.1 n') ⟨τ, w110329 i ?_⟩
        rw [map_mul, w844720, e, OneMemClass.coe_one, map_one, mul_one, ← Algebra.smul_def,
          inv_smul_smul₀ fun e : k = 0 => n (e ▸ zero_mem Q)]
      let ψ : B i →+* A i := (φ.comp (B i).val.toRingHom).codRestrict _ fun b => w734432 i b b.2
      obtain ⟨P, π, h, hr⟩ := pt i (ε.comp ψ) fun a =>
        (congrArg ε (Subtype.ext (w035625 i a))).trans (w873955 _ (mQ i _ (ι a).2))
      refine ⟨⟨i, P, π, h⟩, (residue_ne_zero_iff_isUnit _).1 fun z => w636152 ?_⟩
      rw [show (⟨_, w456038⟩ : A i) = ⟨_, mQ i k hk⟩ * ∑ l, ⟨_, mQ i _ (a l).2⟩ * ψ (g i l) from Subtype.ext (by
        simp [Algebra.smul_def, w844720, ψ, c]), map_mul, map_sum]
      refine mul_eq_zero_of_right _ (.trans ?_ z)
      simp only [map_sum, map_mul, hr, c, w873955, RingHom.comp_apply])
    (fun l => ⟨i l, P l, π l, hπ l⟩) (fun l l' k => w713276 l l' fun b => by
      obtain ⟨w456038, w475049⟩ := w118672 ⟨_, _, _, hπ l⟩ ⟨_, _, _, hπ l'⟩ k
      obtain ⟨o, o'⟩ := And.intro (on ⟨_, _, _, hπ l'⟩) (w937026 ⟨_, _, _, hπ l'⟩)
      obtain ⟨s, s1, s2, w624511⟩ := (S.w537560 (i l) (i l')).1 ((V (P l')).comap φ) (fun x k => w456038 (w734432 _ x k))
        (fun x k => o (w734432 _ x k)) b b.2
      refine ⟨⟨s, s1⟩, ⟨_, w624511⟩, fun z => s2 ((cm ..).1 ((w783424 (o' ⟨s, s1⟩)).2
        ((w021514 (hV _).v834982).1 ((hr ..).trans z)))), rfl, ?_⟩
      rw [← hr, ← hr, ← hr, ← map_mul]
      refine w007417 (hV _).v834982 ?_ (o' _)
      simpa using w521211 (o (w734432 _ s s1)) (w456038 (w734432 _ _ b.2)) (o' ⟨s, s1⟩) (w475049 b)) (by simpa only [← hr] using dep)
  have w085012 := fun q => (on (p q)).trans (hV _).le
  obtain ⟨f, f1, f2⟩ := w045661 hL (P := fun q => (p q).P) (fun q q' k => w560302 q q' ⟨_, fun x l =>
      (show (p q).P = (p q').P from k) ▸ (hV _).w305471 (on (p q) l)⟩) (fun q => t0 (p q).i) (fun q => (gen _ _ (w085012 q)).2)
    (fun q => a q) (G := fun j => φ (G j)) (fun q j => (p q).π (g _ j)) (w744003 ▸ Submodule.span_le.2 fun _ ⟨y, k, e⟩ => by
      obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((hG.2.1 y).1 k)
      rw [← e, map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, w731930, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    (fun q j => by simpa only [hg, map_div₀, map_pow] using (p q).h (g _ j)) fun j => by
      simpa using congrArg Q.subtype (congrFun rel j)
  have w694462 : ∀ i j z, f * φ (θ j) * z = φ (θ j) / φ (θ i) * (f * φ (θ i) * z) := fun i j z => by
    have := t0 i
    field_simp
  refine v761359 (Q := Q) (fun k => hO (eq_top_iff.2 fun a _ => (hQ a).1 (k.ge trivial))) A (fun j => φ (θ j)) f
    (fun q => (p q).P.R) (fun q => V (p q).P) q₀ _ t0 (fun j => ?_) (fun q => hV _) (on _)
    (fun j q q' k => w560302 q q' ⟨j, k⟩) (fun W k => (S.cover _ (w085426 W k)).imp fun j l =>
      le j W.toSubring l fun a => (k a).2) w537560 (fun j W w247127 w187560 => ?_) (fun j ⟨W, w247127, w187560⟩ z w617143 w020316 w209388 => ?_)
    (fun j q k z w617143 w020316 => ?_) fun k s s1 s2 w624511 => ?_
  · obtain ⟨s, hs⟩ := (B j).fg_iff_finiteType.2 (S.patch j).fin
    refine ⟨φ '' s, s.finite_toSet.image _, le_antisymm (le j _ (fun b k => ?_) fun a k =>
      Subring.subset_closure (.inr ⟨a, k, rfl⟩)) (Subring.closure_mono (Set.union_subset_union_left _
        (Set.image_mono (hs ▸ Algebra.subset_adjoin))))⟩
    refine Subring.mem_comap.1 (Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 (hs.ge k)))
    rintro a (⟨a, rfl⟩ | k)
    exacts [Subring.subset_closure (.inr ⟨_, (ι a).2, (w035625 j a).symm⟩), Subring.subset_closure (.inl ⟨a, k, rfl⟩)]
  · obtain ⟨w, s, Z, s1, s2, w624511⟩ := S.w649625 _ (w085426 W w247127)
    refine ⟨w, φ s, φ '' Z, ?_⟩
    simp only [← map_pow, ← map_div₀, cm]
    exact ⟨fun j => w734432 j _ (s1 j).1, (w624511 _ j fun x k => w187560 (w734432 j x k)).1 s2, fun k => le j _ ((s1 j).2.up
      (fun x k => w187560 (w734432 j x k)) s2 (w811776 w247127 w247127) fun x l => k ⟨x, l, rfl⟩) fun a l =>
        ⟨(w247127 a).2 l, (w247127 a).2 l, a, l, by simp [c]⟩, fun j U k l _ ⟨x, y, e⟩ =>
          e ▸ (w624511 _ j fun x l => k (w734432 j x l)).2 l y⟩
  · obtain ⟨k, w456038, -, U, u1, w780697, w991243, b, w747348, w583709⟩ := (sc j).1 ⟨_, w085426 W w247127, fun x k => w187560 (w734432 j x k)⟩ _ w209388 fun P h => by
      have h' : (A j : Set K) ⊆ P.R := le j P.R.toSubring (fun b k => (hL.w130204 ..).2 (h b k)) fun a _ => P.w329091 a
      rw [← hL.w130204]
      by_cases k : P ∈ Set.range fun q => (p q).P
      · obtain ⟨q, rfl⟩ := k
        exact w694462 _ j z ▸ mul_mem (ratio _ _ _ h' (w085012 q)) ((w313095 (f2 q z (w020316 q h'))).2 (mul_mem ((p q).P.w329091 _)
          (w088531 hL (t0 _) (gen _ _ (w085012 q)).2 (h' w617143))))
      · exact mul_mem ((hL.w130204 ..).2 (add_neg_cancel (X.K P) ▸ P.w058150 hL.w633397 (f1 P k) (.inr (gen j P h').2.ge)))
          (h' w617143)
    rw [Algebra.smul_def, ← mul_assoc] at w456038 w991243
    exact ⟨k, w456038, U, u1, le j U.toSubring w780697 fun a => (u1 a).2, w991243, fun l =>
      have ⟨_, _, a, a1, a2, _⟩ := l (w734432 j b w747348); w583709 a a1 a2⟩
  · have e : ∀ z, ((c (a q) / φ (θ (p q).i)) • X.D) z = c (a q) * (X.D z / φ (θ (p q).i)) := fun z => by
      rw [Derivation.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine w694462 _ j z ▸ w047662 (ratio _ _ _ k (on _)) ((w783424 (w403997 (hV _).le (f2 q z w020316))).2 (e z ▸
      (w537560 j _ _ _ k (on (p q)) (w761435 _) (le _ _ (fun b l => ⟨on _ (w734432 _ b l), ?_⟩) fun a l =>
        ⟨on _ (mQ _ a l), by simp [c]⟩) w617143).2))
    rw [e, w107538 _ ⟨b, l⟩]
    rcases node q with h | ⟨l', h⟩
    · exact mul_comm (φ _) _ ▸ w047662 (on _ (w734432 _ _ (δ _ _).2))
        ((w021514 (hV _).v834982).1 ((residue_eq_zero_iff _).2 h))
    · refine w047662 (k (mQ j _ (a q).2)) ((w783424 (w937026 _ _)).2 ((w021514 (hV _).v834982).1 ?_))
      generalize (⟨b, l⟩ : B (p q).i) = b
      revert b
      exact h ▸ fun b => (hr l' _).trans ((he l').2 b)
  · specialize f2 q₀
    specialize w085012 q₀
    generalize p q₀ = p at *
    have eq : ∀ {x u v}, x - c u ∈ p.P.R.nonunits → x - c v ∈ p.P.R.nonunits → u = v := fun {x u v} k l =>
      sub_eq_zero.1 (v500185 p.P.w329091 (map_sub c u v ▸ sub_sub_sub_cancel_left _ _ x ▸ sub_mem l k))
    let π : B p.i →ₐ[O] Q := { p.π with
      commutes' := fun a => Subtype.ext (eq (p.h _) (by rw [w035625]; exact sub_self (c (ι a)) ▸ zero_mem _)) }
    let ρ := Algebra.TensorProduct.productMap (.id O Q) π
    have hρ : ∀ τ, μ p.i τ - c (ρ τ) ∈ p.P.R.nonunits := fun τ => by
      induction τ with
      | tmul a b => simpa [w844720, ρ, mul_sub, c, φ, π] using w047662 (p.P.w329091 a) (p.h b)
      | add a b k l => simpa [add_sub_add_comm] using add_mem k l
    obtain ⟨σ, σ1, σ2⟩ := ((hV _).mem s).1 (on p s1)
    choose τ hτ using fun b : B p.i => μs _ _ (w624511 _ (sub_mem (w734432 _ b b.2) (mQ _ _ (p.π b).2)) (p.h b))
    refine v058612 (w480019 (mt (Q.coe_mem_nonunits_iff).1 (not_not.2 unit)) (mt ((w783424 (w403997 (hV _).le σ2)).trans
      (w096829 (hV _).v834982)).2 s2)) (S.bound p.i Q p.π _ (fun b => ρ (τ b)) ((gen _ _ w085012).1.imp fun b k l =>
        k (by simpa [l] using p.h (δ _ b))) (fun b => eq (hρ _) ?_) fun M _ _ D h h0 b b' => ?_)
    · have := f2 _ (p.h b)
      rw [map_sub, X.D.map_algebraMap, sub_zero, w107538] at this
      convert w047662 (p.P.w329091 k) (add_mem (w047662 (w085012 s1) this) (w047662 (p.P.w329091 (a q₀))
        (w521211 (w085012 s1) (w085012 (w734432 _ _ (δ _ b).2)) σ2 (p.h _)))) using 1
      simp only [hτ, map_mul, c, φ]
      ring
    · obtain ⟨L, l⟩ := v423472 π D h fun a => h0 _ ⟨a, rfl⟩
      refine (l _ _).symm.trans ((congrArg L (w110329 _ ?_)).trans (l _ _))
      simp only [map_mul, map_sub, w844720, hτ, OneMemClass.coe_one, map_one]
      change _ * (_ - c (p.π _) * _) = _ * (_ - c (p.π _) * _)
      ring

end w439130.w893729.v240138
