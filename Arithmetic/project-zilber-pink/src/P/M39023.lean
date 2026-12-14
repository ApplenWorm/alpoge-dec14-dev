import P.M21750
import P.M23964
import P.M72093
import P.M29799
import P.M73925

set_option autoImplicit false
noncomputable section
namespace w299695.w747705
open w810138.F w299695.v715206 w299695.w350316 MvPolynomial IntermediateField
open w810138 (w478944)

def w280918 (D : ℕ) (K : Subfield ℂ) : Prop := ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ K) ∧
  v893965 (adjoin ℚ (Set.range t)) D K
def w702044 (K : Subfield ℂ) : Subfield ℂ := (algebraicClosure K ℂ).toSubfield
def w056248 (K : Subfield ℂ) (ζ : ℂ) {w : ℕ} (s : Fin w → ℂ) : Subfield ℂ := Subfield.closure (K ∪ {ζ} ∪ Set.range s)

variable {D z w : ℕ} {K : Subfield ℂ} {ζ : ℂ}

theorem w280918.v971903 (h : w280918 D K) : Countable K := by
  obtain ⟨r, t, -, -, L, h1, -, h3⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (adjoin ℚ (Set.range t)) L).trans
    (max_le ((cardinalMk_adjoin_le _ _).trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact (Set.inclusion_injective h3).countable
theorem w280918.v585129 (h : w280918 D K) : 0 < D := by
  obtain ⟨r, t, -, -, L, h1, h2, -⟩ := h
  exact Module.finrank_pos.trans_le h2
theorem w694621 : (K : Set ℂ) ⊆ w702044 K := fun x hx => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))
theorem w441582 (s : Fin w → ℂ) : K ≤ w056248 K ζ s := fun _ h => Subfield.subset_closure (.inl (.inl h))
theorem w582052 (s : Fin w → ℂ) (i) : s i ∈ w056248 K ζ s := Subfield.subset_closure (.inr ⟨i, rfl⟩)
theorem w482413 [Countable K] (s : Fin w → ℂ) : Countable (w056248 K ζ s) := by
  have : Countable ((K : Set ℂ) ∪ {ζ} ∪ Set.range s : Set ℂ) :=
    (((Set.countable_coe_iff.1 ‹_›).union (Set.countable_singleton _)).union (Set.countable_range s)).to_subtype
  exact Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem w401158 {s : Fin w → ℂ} : AlgebraicIndependent (w702044 K) s ↔ AlgebraicIndependent K s :=
  ⟨fun h => AlgebraicIndependent.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective
    (show AlgebraicIndependent (algebraicClosure K ℂ) s from h), fun h => h.algebraicClosure⟩

theorem w101697 (hz : 0 < z) (hζ : ζ ^ z = 1) (A : Type) [Field A] [Algebra A ℂ] (s : Fin w → ℂ)
    (h : ∀ L : IntermediateField A ℂ, (K : Set ℂ) ⊆ L ∧ ∀ i, s i ∈ L) : v893965 A z (w056248 K ζ s) := by
  obtain ⟨L, h1, h2, h3⟩ := w139191 (A := A) hz hζ
  refine ⟨L, h1, h2, (Subfield.closure_le (t := L.toSubfield)).2 (Set.union_subset (Set.union_subset (h L).1 h3) ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact (h L).2 i

theorem w582154 {A : Type} [Field A] [Algebra A ℂ] {E : Subfield ℂ} {n d : ℕ} {B : Set ℂ} (h : v893965 A n E) (h' : v893965 E d B) :
    v893965 A (n * d) B := h.trans fun _ hL => h'.over fun a => ⟨⟨a, hL a.2⟩, rfl⟩

theorem w366212 (hK : w280918 D K) (hz : 0 < z) (hζ : ζ ^ z = 1) {s : Fin w → ℂ} (hs : AlgebraicIndependent K s) :
    ∃ (r : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧ v893965 (adjoin ℚ (Set.range b)) (D * z) (w056248 K ζ s) := by
  obtain ⟨r, t, ht, w858620, hG⟩ := hK
  have hle : Algebra.adjoin ℚ (Set.range t) ≤ (K.toIntermediateField fun q => by simp).toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact w858620 i)
  letI : Algebra (Algebra.adjoin ℚ (Set.range t)) K :=
    ((algebraMap (Algebra.adjoin ℚ (Set.range t)) ℂ).codRestrict K fun a => hle a.2).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin ℚ (Set.range t)) K ℂ := .of_algebraMap_eq fun _ => rfl
  have hi := AlgebraicIndependent.sumElim_iff.2
    ⟨ht, AlgebraicIndependent.restrictScalars (K := K) (fun a b h => Subtype.ext (congrArg (fun x : K => (x : ℂ)) h)) hs⟩
  refine ⟨_, Sum.elim s t ∘ finSumFinEquiv.symm, hi.comp _ (Equiv.injective _), ?_⟩
  rw [(Equiv.surjective _).range_comp, Set.Sum.elim_range]
  refine (hG.over fun a => ⟨⟨a, adjoin.mono _ _ _ Set.subset_union_right a.2⟩, rfl⟩).trans fun L hL =>
    w101697 hz hζ L s fun L' => ⟨fun a ha => L'.algebraMap_mem ⟨a, hL ha⟩, fun i => L'.algebraMap_mem
      ⟨s i, L.algebraMap_mem ⟨s i, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩⟩⟩

section
variable {κ : Type}
theorem w865250 {a b y z : κ → ℂ} (hy : w478944 a y) (hz : w478944 b z) (hyz : w478944 y z) : w478944 a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  exact ⟨t⁻¹ * u * s, by simp [hs, ht, hu], by rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ ht]⟩
theorem w680718 {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : w047238 E d x) (hp : w478944 x y) : w047238 E d y := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact v286093.w104121 (fun a b => mul_div_mul_left _ _ hs) h
end

variable (f : w409063) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {w060384 : Set A → Prop}
  {sp : A → Set A} {w632472 : Set A → ℕ → Prop} (hM : v827334 X θ 𝒯) (hS : Spec X θ w060384 sp w632472 ζ) (hz : 0 < z) (hζ : ζ ^ z = 1)
  (hK : w280918 D K) {δ : ℕ} {V : Set A} (hV : w981314 X θ K δ V)
include f hM

theorem v815322 {W : Set A} (hW : w989219 X (w357546 θ) W) : dim X (w357546 θ) W ≤ Fintype.card κ := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  rw [(f.w602140 A κ X θ 𝒯 hM).2 W c hW ⟨τ, hτ, hc⟩]
  exact (f.w294458 κ _ (((f.w227671 A κ X θ 𝒯 hM).2 c).1 W hW ⟨τ, hτ, hc⟩).1).2.1

include hS hK hV
theorem w724722 {W : Set A} (hW : w061664 X (w357546 θ) w060384 V W) : ∃ p ∈ X, v807956 X θ (w702044 K) p = W := by
  have := hK.v971903
  have hac := w642057 K
  have hN := f.w398042 A X (w357546 θ) (f.w602140 A κ X θ 𝒯 hM).1
  obtain ⟨p, hpW, w791558⟩ := (f.w508321 A κ X θ 𝒯 hM).1 W (w702044 K) hW.1 (Set.countable_coe_iff.mp (w963267 K))
  have hpX : p ∈ X := (w791558 hpW).1
  have hsub := ((f.w508321 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (w702044 K) hac p hpX).1
  have w169846 := ((f.w913482 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.1 (w702044 K) hac p hpX).2
  refine ⟨p, hpX, by_contra fun w713276 => ?_⟩
  have hlt : W ⊂ v807956 X θ (w702044 K) p := lt_of_le_of_ne w791558 (Ne.symm w713276)
  have h1 := hW.2.2 _ hsub hlt fun τ hτ => by
    obtain ⟨T, hT, w778637⟩ := hV.v417229 w694621
    have hp := hW.2.1 hpW
    rw [w778637] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have h4 := (hN.2.2.2.2 W hW.1).2 _ hsub hlt
  rw [w169846 W hpW w791558, w169846 _ (w791558 hpW) subset_rfl] at h1
  omega

variable {b n C d₀ : ℕ} (hb : 0 < b) (hX : ∀ d, ∀ p ∈ X, w047238 ⊥ d (θ p) → ∃ N ≤ b * d ^ b, w632472 (sp p) N)
  (hO : w587236 X θ sp w632472 (δ + 1) n C) (hd : ∀ d, d ^ n ≤ C ^ n * (b * (D * z * d) ^ b) → d ≤ d₀)
include hz hζ hb hX hO hd

theorem v779970 {p : A} (hp : p ∈ X) (hW : w061664 X (w357546 θ) w060384 V (v807956 X θ (w702044 K) p)) (hw : dim X (w357546 θ) (v807956 X θ (w702044 K) p) = w)
    {c₀ : κ} (hc : θ p c₀ ≠ 0) {j : Fin w → κ} {s : Fin w → ℂ} (hj : v343061 θ c₀ p ∘ j = s) (hs : AlgebraicIndependent K s) :
    p ∈ {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} ∧ ¬ v383889 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = s i * θ τ c₀} p ∧
      w047238 (w056248 K ζ s) d₀ (θ p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, w632472 (sp p) N := by
  classical
  subst hw hj
  have := hK.v971903
  have hac := w642057 K
  obtain ⟨r, t, ht, hG⟩ := w366212 hK hz hζ hs
  have w960916 : ∀ d, ∀ q ∈ X, w047238 (w056248 K ζ (v343061 θ c₀ p ∘ j)) d (θ q) → ∃ N ≤ b * (D * z * d) ^ b, w632472 (sp q) N :=
    fun d q hq w877104 => v286093.w845540 f.w227671 f.w177008 f.w508321 hM hS (hX _) (fun x c G h1 ⟨L, a1, a2, a3⟩ h2 h3 => by
      obtain ⟨w747348, w583709⟩ := (w582154 (B := Set.range x) hG ⟨L, a1, a2, by
        rintro _ ⟨i, rfl⟩
        simpa [h1] using a3 c i⟩).v807101
      exact v141761.spec f.w067705 ht x _ G w747348 w583709 h2 h3) hq w877104
  have hpV : p ∈ {τ ∈ V | ∀ i, θ τ (j i) = (v343061 θ c₀ p ∘ j) i * θ τ c₀} :=
    ⟨hW.2.1 ⟨hp, fun _ _ h => h⟩, fun i => (div_mul_cancel₀ _ hc).symm⟩
  have hnj := f.w649489 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS (w702044 K) (w963267 K) hac V (hV.v417229 w694621) p hp hW c₀ j hc
    (w401158.2 hs)
  have w359664 : ∀ c, v343061 θ c₀ p c ∈ algebraicClosure (w056248 K ζ (v343061 θ c₀ p ∘ j)) ℂ := fun c => by
    refine w324134 (K := w702044 K) _
      (fun k hk => w531857 (w441582 _) (mem_algebraicClosure_iff.1 hk)) (w582052 _) (w401158.2 hs) _ fun hi => ?_
    have hle := ((((f.w508321 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (w702044 K) hac p hp).2 c₀ hc).2 _).2
      ⟨Fin.cons c j, by rw [Fin.comp_cons]; exact hi⟩
    omega
  obtain ⟨d, σ, w454221, w274796, hpd, w528057⟩ := (f.w948529 _ (w482413 (v343061 θ c₀ p ∘ j))).2.2 κ (θ p) (hM.ne p hp) fun c₁ c => by
    rw [← v286093.w378327 hc]
    exact mem_algebraicClosure_iff.1 (div_mem (w359664 c) (w359664 c₁))
  have w569504 : ∀ i, σ i ζ = ζ := fun i => w454221 i ζ (Subfield.subset_closure (.inl (.inr rfl)))
  choose q hq w788513 using fun i => hS.w670872 (σ i) (w569504 i) p hp
  have hqV := fun i => ((((f.w913482 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.2 (σ i) (w569504 i)).2 p (q i) (hq i)).2 _ (w454221 i)).2 _
    ((hV.v288850 _ (w441582 _) c₀ j _ (w582052 _)).v417229 subset_rfl)
  have hinj : ∀ i i', w478944 (θ (q i)) (θ (q i')) → i = i' := fun i i' h =>
    w528057 i i' (w865250 (hq i).2.2 (hq i').2.2 h)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨L, a1, a2, a3⟩ := hpd
  have w350140 : 0 < d := Module.finrank_pos.trans_le a2
  have hD := hK.v585129
  have w223204 : d ≤ d₀ := hd d (by
    have := hO _ (hV.v288850 ⊤ (Set.subset_univ _) c₀ j (v343061 θ c₀ p ∘ j) fun _ => trivial) (dim X (w357546 θ) (sp p))
      (b * (D * z * d) ^ b) (Finset.univ.image q) (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun i _ =>
        ⟨(hqV i).1.1 hpV, w788513 i, w960916 d _ (hq i).2.1 (w680718 (w274796 i) (hq i).2.2)⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg q (hinj i i' h))
      (Finset.forall_mem_image.2 fun i _ h => hnj ((hqV i).2 h))
    rwa [hcard] at this)
  exact ⟨hpV, hnj, ⟨L, a1, a2.trans w223204, a3⟩, w960916 d₀ p hp ⟨L, a1, a2.trans w223204, a3⟩⟩

theorem w970654 {W : Set A} (hW : w061664 X (w357546 θ) w060384 V W) (hw : dim X (w357546 θ) W = w) :
    (∀ c : Fin (w + 2) → κ, ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ w042895 K ((Fintype.card κ + 1) * (z * d₀) + 1) P ∧
      ∀ τ ∈ W, eval (θ τ ∘ c) P = 0) ∧
    ∃ p ∈ X, IsLeast {S | w060384 S ∧ W ⊆ S} (sp p) ∧ ∃ N ≤ b * (D * z * d₀) ^ b, w632472 (sp p) N := by
  have hle := v815322 f hM hW.1
  obtain ⟨p, hp, rfl⟩ := w724722 f hM hS hK hV hW
  have hac := w642057 K
  have w156263 : ∀ c₀, θ p c₀ ≠ 0 → ∃ j : Fin w → κ, AlgebraicIndependent K (v343061 θ c₀ p ∘ j) := fun c₀ hc =>
    (((((f.w508321 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (w702044 K) hac p hp).2 c₀ hc).2 w).1 hw.ge).imp fun _ => w401158.1
  refine ⟨fun c => ?_, p, hp, ⟨⟨(hS.least p hp).1.1, ((f.w913482 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.1 (w702044 K) hac p hp).1⟩,
    fun S h => (hS.least p hp).2 ⟨h.1, h.2 ⟨hp, fun _ _ h => h⟩⟩⟩, ?_⟩
  · have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) K), P ≠ 0 ∧ k ≤ (Fintype.card κ + 1) * (z * d₀) + 1 ∧
        P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap K ℂ) (rename c P)) = 0 := by
      by_cases hc : θ p (c 0) = 0
      · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
      obtain ⟨R, r1, r2, w080042⟩ := w424925 (A := K) (n := z * d₀) (v343061 θ (c 0) p) (w156263 _ hc) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := (v779970 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.1
        exact w582154 (w101697 hz hζ _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap K _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
        (c ∘ Fin.succ)
      obtain ⟨P, p1, p2, w042049⟩ := v134199 R r1
      refine ⟨_, P, p1, (r2.trans (Nat.mul_le_mul_right _ (by omega))).trans (Nat.le_succ _), p2, ?_⟩
      rw [← v286093.w194596 (p2.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← w080042, ← w042049]
      congr 2
      funext i
      exact Fin.cases (div_self hc) (fun _ => rfl) i
    obtain ⟨k, P, p1, p2, w042049, w182631⟩ := this
    refine ⟨map (algebraMap K ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 p1,
      ⟨⟨k, p2, w042049.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
    rw [← eval_rename, ← map_rename]
    exact hτ.2 _ ⟨k, _, w042049.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact w694621 (Subtype.prop _), rfl⟩ w182631
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := w156263 c₀ hc
    exact (v779970 f hM hS hz hζ hK hV hb hX hO hd hp hW hw hc rfl hj).2.2.2

theorem w064531 {n₀ : ℕ} (h₀ : 0 < d₀) (hn : ∀ a, a ^ n ≤ C ^ n * (b * (D * z * d₀) ^ b) → a ≤ n₀) (𝒮 : Finset (Set A))
    (w042600 : ∀ W ∈ 𝒮, w061664 X (w357546 θ) w060384 V W) : 𝒮.card ≤ n₀ * (Fintype.card κ + 1) ^ (Fintype.card κ + 3) := by
  classical
  have := hK.v971903
  have hD := hK.v585129
  have hac := w642057 K
  have hKc : Countable (w702044 K) := w963267 K
  have w375782 : ζ ∈ w702044 K := mem_algebraicClosure_iff.2
    ⟨_, (Polynomial.monic_X_pow_sub_C (1 : K) hz.ne').ne_zero, by simp [hζ]⟩
  have w169846 := (f.w913482 A κ X θ 𝒯 w060384 sp w632472 ζ hM hS).2.2
  choose tt w654578 using (f.w464591 _ hKc).2
  have key : ∀ W : 𝒮, ∃ (v : Fin (Fintype.card κ + 1) × κ × Σ w : Fin (Fintype.card κ + 1), Fin w → κ) (p : A), p ∈ X ∧
      v807956 X θ (w702044 K) p = W ∧ dim X (w357546 θ) (sp p) = v.1 ∧ p ∈ {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} ∧
      ¬ v383889 X θ sp {τ ∈ V | ∀ i, θ τ (v.2.2.2 i) = tt v.2.2.1 i * θ τ v.2.1} p ∧
      ∃ N ≤ b * (D * z * d₀) ^ b, w632472 (sp p) N := fun ⟨W, hW⟩ => by
    have hW := w042600 W hW
    obtain ⟨p, hp, e⟩ := w724722 f hM hS hK hV hW
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (hM.ne p hp)
    obtain ⟨j, hj⟩ := ((((f.w508321 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 (w702044 K) hac p hp).2 c₀ hc).2 (dim X (w357546 θ) W)).1
      (by rw [e])
    obtain ⟨σ, w807033, w795788⟩ := (f.w948529 _ hKc).1 _ _ _ hj (w654578 _)
    obtain ⟨p', hconj, -⟩ := hS.w670872 σ (w807033 ζ w375782) p hp
    have e' := (((w169846 σ (w807033 ζ w375782)).2 p p' hconj).2 _ w807033).1.trans e
    obtain ⟨-, hp', a, ha, w484628⟩ := hconj
    have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun w484628 c
    have h1 := v779970 f hM hS hz hζ hK hV hb hX hO hd hp' (e' ▸ hW) (by rw [e']) (c₀ := c₀)
      (by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc)) (j := j) (funext fun i => by
        rw [← w795788 i]
        simp only [Function.comp_apply, v343061, hθ, map_div₀]
        exact mul_div_mul_left _ _ ha) (w401158.1 (w654578 _))
    exact ⟨(⟨_, Nat.lt_succ_of_le (v815322 f hM (hS.sub _ (hS.least p' hp').1.1).1)⟩, c₀,
      ⟨⟨_, Nat.lt_succ_of_le (v815322 f hM hW.1)⟩, j⟩), p', hp', e', rfl, h1.1, h1.2.1, h1.2.2.2⟩
  choose v p w456038 w475049 w303567 w824431 w353047 w629055 using key
  have hinj : ∀ W W', w478944 (θ (p W)) (θ (p W')) → W = W' := fun W W' h => Subtype.ext (by
    rw [← w475049, ← w475049]
    exact (((w169846 (RingEquiv.refl ℂ) rfl).2 _ _ ⟨w456038 W, w456038 W', h⟩).2 _ fun _ _ => rfl).1.symm)
  rw [← Fintype.card_coe]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := v) (fun _ _ => Finset.mem_univ _) n₀ fun u _ => hn _ ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · rw [← Finset.card_image_of_injective (f := p) _ fun i i' h => hinj i i' ⟨1, one_ne_zero, by rw [h, one_smul]⟩]
    exact hO _ (hV.v288850 ⊤ (Set.subset_univ _) u.2.1 u.2.2.2 (tt u.2.2.1) fun _ => trivial) u.1 _ _
      (Nat.succ_le_of_lt (by positivity))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ ⟨w824431 W, w303567 W, w629055 W⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ h => congrArg p (hinj i i' h))
      (Finset.forall_mem_image.2 fun W hW => (Finset.mem_filter.1 hW).2 ▸ w353047 W)
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_fun]
    generalize Fintype.card κ = m
    have : ∑ x : Fin (m + 1), m ^ (x : ℕ) ≤ (m + 1) * (m + 1) ^ m := by
      refine (Finset.sum_le_card_nsmul _ _ ((m + 1) ^ m) fun x _ => ?_).trans (by simp)
      exact (Nat.pow_le_pow_left (Nat.le_succ m) _).trans (Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.lt_succ_iff.1 x.2))
    calc _ ≤ (m + 1) * ((m + 1) * ((m + 1) * (m + 1) ^ m)) := by gcongr; omega
      _ = _ := by ring

end w299695.w747705
