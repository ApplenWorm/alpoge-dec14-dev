module
public import P.M73951
public import P.M42907
public import P.M18571
public import P.M81976
public import P.M82953
public import P.M94007
public import P.M35996
public import P.M88644
public import P.M72554
public import P.M61191
public import P.M61224

@[expose] public section

noncomputable section
namespace w387988.w430892.w870462
open NumberField Height Module MvPolynomial w351061 w439130.V w439130.V.w618655

private theorem w689767 {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : w854558 e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨w455305, hp0, hpx⟩ := v074912.w323727.w592472 hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨w455305.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem w568280 {K F σ : Type} [Field K] [Field F] (z : v294081 K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.v245946 a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.v854966 hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.v939105 hp.1 (hx i), hp.2]⟩

private theorem w864752 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (w951798 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, w152520, w954584, w757326⟩ := h3 b
  exact ⟨H, w152520, (w951798 _ ℤ _ _ H H).1 h w954584, w757326⟩

open Classical in
private def w393044 {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def w857605 {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem w134487 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (w393044 W b) = w857605 W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [w393044, w857605]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [w393044, w857605, h]

private theorem w213103 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    w857605 W W = w335607 W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [w857605, w335607]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [w857605, w335607, v958394, h]

private theorem w382321 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (v812463 W) Q : gen W) : C) = aeval (w335607 W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, v812463]

private theorem w672273 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (w393044 W) Q) = aeval (w857605 W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => w134487 W x b)

private theorem w624019 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (w393044 W) Q) = ((aeval (v812463 W) Q : gen W) : C) := by
  rw [w672273, w213103, w382321]

private theorem w716302 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [v294081.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := hx
  exact ⟨a, b, (w951798 _ ℤ _ _ a a).1 h ha, (w951798 _ ℤ _ _ b b).1 h hb, w055743, hab⟩

private theorem w298764 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g w x) : w854558 g' w x := by
  obtain ⟨H, w152520, w954584, w757326⟩ := hx
  exact ⟨H, w152520, (w951798 _ ℤ _ _ H H).1 h w954584, w757326⟩

theorem w339210 {G : ℕ → ℕ} (w864562 : w767388 G) (hT : v483322 G) (S : w192698) (g : ℕ)
    (θ : S.k) (hS : S.w534570 g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (w605702 : ∀ i, w536890 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.w402805 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.v080867 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (w860526 : ∀ D, w243684 w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => v220501 θ lam y t)
    (w240261 : ∀ i, w854558 m (fun t : T₀ => v220501 θ lam y t) (v220501 θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, v992012 (G^[90] m) h ∧
      aeval (v220501 θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), w440010 (v220501 θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, w142145 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w174552 G w864562
  obtain ⟨hL, -, w755951, -, -, -, -, w158879, w653367⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := v220501 θ lam y with w591657
  have w304552 : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (w864562.2 m)
  set m₁ := G m with w035041
  have w595072 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have w374007 : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, w854558 m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, w152520, w954584, w757326⟩ := w240261 i
    exact ⟨H, w152520, (w951798 _ ℤ _ _ H H).1 (by omega) w954584, w757326⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => w689767 hind (w240261 i)
  obtain ⟨w107538, w637352⟩ := w326537 W T₀ hind halg
  set P := w258928 W w107538 with w799076
  have w982678 : w260337 (G m₁) P (w037091 T₀) := w477733 hL w864562 W T₀ w107538 m₁ w595072 hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, w632629, w435797⟩ := w246855 S g θ hθ C N p n o y lam w hy w860526 T₀ hT₀ hind halg w107538 j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => v015178 S θ lam y hθ n o j₀ w107538 (J s) with w388461
  obtain ⟨hQf, w004698⟩ := w337041 hL w864562 S g θ hS hθ C N p n o y lam w605702
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ w374007 w595072 T₀ hind hsz₁ w107538 w637352 j₀ (J 0) w632629
  obtain ⟨B, w480745, w314780, hB, w278017, w225198⟩ := w205434 hL w864562 S g θ hS hθ C N p n o y lam w w605702 hy m₁ w374007
    w595072 T₀ hind hsz₁ w107538 w637352 j₀ J
  set g₂ := G^[20] m₁ with w165619
  set g' := 2 * G g₂ with w647003
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have w625170 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have w764194 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have w826957 : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have w046593 : G g₂ ≤ g' := by omega
  have w257892 : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have w417284 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (w864562.2 b)
  have w801017 : 2 ≤ g' := by have := w417284 g₂; omega
  obtain ⟨pp, q, hpq, w757326⟩ := w158879 g₂ P (w037091 T₀) f (w864752 w625170 w982678) w435797 fun i => hQf (J i)
  have w173190 : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact w314780.trans (w826957.trans w046593)
  obtain ⟨w461153, w531734, w617340⟩ := w653367 g' P (w037091 T₀) B (fun β => β.1)
    (w864752 (w625170.trans (w826957.trans w046593)) w982678) w637352 w173190
    (fun β i => w326829 (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : w198150 := { K := P.K, τ := Fin T₀.card, y := P.x ∘ w037091 T₀, indep := w982678.2.1 }
  set g₃ := G^[4] g' with w750135
  set 𝒢 : Finset P.K := w461153 ∪ w480745 ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with w089128
  have w029106 : f 0 ≠ 0 := w632629
  have w794032 : Field.w133511 g₃ E.y 𝒢 := by
    have w688265 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((w461153.card + w480745.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have w036854 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : w461153.card ≤ G^[1] g' := w531734.1
      have hb : w480745.card ≤ G^[1] g' := w278017.1.trans (w826957.trans (w046593.trans w257892))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (w826957.trans (w046593.trans (w257892.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (w252694 1 g' _ _ ha hb).1
      have s2 := (w252694 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := w417284 (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have w624511 := (w252694 3 g' _ _ s2 h3).1
      exact hc1.trans w624511
    · intro t ht
      rw [w089128] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact w298764 w688265 (w531734.2 t ht)
          · exact w298764 ((w826957.trans (w046593.trans w257892)).trans w688265) (w278017.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact w298764 ((w826957.trans (w046593.trans w257892)).trans w688265) (w004698 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (w004698 (J 0)) (w004698 (J 0))).2.2.2.1)
        exact w298764 ((w046593.trans w257892).trans w688265) h
  have w887369 : E.w889322 g₃ P.x := by
    have w308178 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (w625170.trans (w826957.trans (w046593.trans
      (hle 0 4 g' (by norm_num)))))
    have w626430 : G m₁ ≤ g₃ := w625170.trans (w826957.trans (w046593.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => w298764 w626430 (w982678.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans w308178)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans w308178
  obtain ⟨h₁, hb₁, w887200, w167635⟩ := w755951 E g₃ (Fin (P.M + 1)) P.x 𝒢 w887369 P.w501751 w794032
  obtain ⟨w430436, hQb, w463123, w779583⟩ := w864035 w864562 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (w037091 T₀) w430436
    with w386867
  refine ⟨bind₁ (w393044 W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have w176092 : g₂ = G^[21] m := it 20 1
    have w237848 : G g₂ = G^[22] m := by rw [w176092, ← Function.iterate_succ_apply' G]
    have w752466 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (w252694 22 m (G g₂) (G g₂) w237848.le w237848.le).1
      rw [w647003]; omega
    have w251875 : G g' ≤ G^[24] m := (w252694 23 m g' g' w752466 w752466).2.2.2.2.2
    have w614141 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl w752466).trans (it 4 23).le
    have w500295 : G g₃ ≤ G^[28] m := (w252694 27 m g₃ g₃ w614141 w614141).2.2.2.2.2
    have w672386 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have w227398 : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans w672386
      have := (w252694 24 m _ _ w251875 hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := w237848.le.trans (hle 22 28 m (by norm_num))
    have hb1 : v992012 (G^[28] m) h₁ := (w951798 _ ℤ _ _ h₁ h₁).1 w500295 hb₁
    have hb2 : v992012 (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (w951798 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (w951798 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have w924906 : v992012 (G^[28] m) (rename (τ := Fin (P.M + 1)) (w037091 T₀) w430436) :=
      (w951798 _ _ _ 0 w430436 w430436).2.2.2.2.2.2.2.2.2.1 ((w951798 _ ℤ _ _ w430436 w430436).1 w227398 hQb) _
    have w728137 : v992012 (G^[28] m + G^[28] m + G^[28] m) h' :=
      (w951798 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((w951798 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) w924906
    have hcp : ∀ b, v992012 1 (w393044 W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (w951798 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [w393044] using h1
      | succ b =>
        simp only [w393044, Fin.cons_succ]
        split_ifs
        · have h1 := (w951798 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (w951798 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have w332115 := (w951798 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 w728137 (w393044 W) hcp
    refine (w951798 _ ℤ _ _ (bind₁ (w393044 W) h') (bind₁ (w393044 W) h')).1 ?_ w332115
    have s1 := (w252694 28 m _ _ le_rfl le_rfl).1
    have s2 := (w252694 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have w624511 := (w252694 30 m _ _ s2 s2).1
    rw [mul_one]
    exact w624511.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [w386867, map_mul]
      refine mul_ne_zero (mul_ne_zero w887200 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq w029106
      · exact fun h0 => w779583 (P.x ∘ w037091 T₀) w982678.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((w624019 W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := w857605 W x with w634853
    have hspec : w440010 P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (w393044 W) Q) = 0 :=
        (w624019 W Q).trans (by rw [show (aeval (v812463 W) Q : gen W) = 0 from hQ]; rfl)
      exact (w672273 W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((w672273 W x h').trans h0)
    simp only [w386867, map_mul] at hxh
    have w420040 : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have w004599 : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have w331345 : aeval x' (rename (τ := Fin (P.M + 1)) (w037091 T₀) w430436) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, w893298, hzx⟩ := w167635 F x' hspec w420040
    have w338755 : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have w025065 : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have w015007 : ¬ w536890 (G g') (x' ∘ w037091 T₀) :=
      w463123 (x' ∘ w037091 T₀) fun h0 => w331345 ((aeval_rename _ _ _).trans h0)
    have w647923 : ∀ e ≤ G g', ¬ w536890 e (x' ∘ w037091 T₀) := fun e he ⟨H, w152520, w954584, w757326⟩ =>
      w015007 ⟨H, w152520, (w951798 _ ℤ _ _ H H).1 he w954584, w757326⟩
    have w650175 : (fun i => z.val (P.x (w037091 T₀ i))) = x' ∘ w037091 T₀ := funext fun i => (hzx _).2
    have w728676 : ¬ w536890 (G g') (fun i => z.val (P.x (w037091 T₀ i))) := by
      have e : (fun i => z.val (P.x (w037091 T₀ i))) = x' ∘ w037091 T₀ := funext fun i => (hzx _).2
      rw [e]; exact w015007
    have w255361 := (w617340 F z fun t ht => w893298 t (by
      rw [w089128]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left w728676
    have w828588 := (w757326 F x' hspec).resolve_left (w647923 _ (hmono 1 1 _ _ le_rfl (w826957.trans w046593)))
    have hfA : ∀ s, f s ∈ z.A := fun s => w893298 _ (by
      rw [w089128]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have w319232 : f 0 ∈ z.A := hfA 0
    have w167271 : (f 0)⁻¹ ∈ z.A := w893298 _ (by rw [w089128]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have w350533 : z.val (f 0) ≠ 0 := (w393598.v122144 z w319232 w167271 w029106).1
    have hint : ∀ v ∉ T, ∃ j, w142145 S.ω.Λ v fun l => z.val (v779970 S θ lam y j l) := by
      intro v w573381
      obtain ⟨j, hj⟩ := hTi v w573381
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases w547309 : W (some (.inr (j, l))) = 0
      · have hp0 : v779970 S θ lam y j l = 0 := Subtype.ext w547309
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using w547309)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact w716302 z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : v779970 S θ lam y j l = v812463 W b := Subtype.ext (by simp [b, v812463, w335607, v958394, w547309]; rfl)
        have w573381 : z.val (v779970 S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [w573381]
        simp [w634853, b, w857605, w547309]
    obtain ⟨a, b, w244673⟩ := w225198 F z (fun t ht => w893298 t (by
      rw [w089128]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) w338755 ⟨0, w350533⟩ T hint
    have w194629 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := w828588
    have w114966 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using w004599
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := w568280 z P.x w338755 (pp s)
          have h2 := w568280 z P.x w338755 (pp 0)
          rw [w025065] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.v939105 h1.1 w319232, z.v939105 h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have w387345 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [w387345, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 w350533)]
    have w206681 : w449595 (fun β : B => z.val ((w258928 W w107538).w965591 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := w255361 a b
      rw [w025065] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set w810378 := logHeight fun s => z.val (f s)
    set w196953 := w449595 (fun β : B => z.val ((w258928 W w107538).w965591 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with w948971
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with w424785
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with w511140
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with w257869
    have w237099 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := w194629
    have w807550 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ w810378 := w114966
    have w695863 : w810378 ≤ w196953 + ST + c1 := w244673
    have w589576 : w196953 ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := w206681
    have w671926 : 0 ≤ A := Nat.cast_nonneg _
    have w704078 : 0 ≤ Hx := logHeight_nonneg _
    have w117785 : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have w579870 : 0 ≤ d := Nat.cast_nonneg _
    have w450995 : 0 ≤ c1 := Nat.cast_nonneg _
    have w589096 : 0 ≤ c2 := Nat.cast_nonneg _
    have w911434 : (g' : ℝ) = 2 * A := by simp [w647003, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [w911434, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      w237099.trans (mul_le_mul_of_nonneg_left (by linarith [w807550, w695863, w589576]) w671926)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε w704078
    have w708344 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have w721131 : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases w547309 : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using w547309)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact w704078
      · have h := w159965.w244254 (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, w547309, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with w423438
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => w721131 i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have w237848 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have w119071 : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (w252694 22 m _ _ w237848.le w237848.le).1
      omega
    have w691230 : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have w595008 : K * (2 * G g₂) ≤ G^[24] m := (w252694 23 m _ _ w691230 w119071).2.1
    have w873529 : K * (2 * G g₂) ≤ G^[90] m := w595008.trans (hle 24 90 m (by norm_num))
    have w562036 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set w128421 := m + finrank ℚ F with w917417
      have hmb : m ≤ w128421 := by rw [w917417]; exact Nat.le_add_right _ _
      have w377502 : finrank ℚ F ≤ w128421 := by rw [w917417]; exact Nat.le_add_left _ _
      have w047994 : K * (2 * G g₂) ≤ G^[24] w128421 := w595008.trans (hmono 24 24 m w128421 le_rfl hmb)
      have w840669 : g' ≤ G^[23] w128421 := (by rw [w647003]; exact w119071 : g' ≤ G^[23] m).trans (hmono 23 23 m w128421 le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] w128421 := fun i => hmono 0 i _ _ (Nat.zero_le _) w377502
      have s := (w252694 23 w128421 _ _ w840669 (hdb 23)).1
      have w331812 : G (g' + finrank ℚ F) ≤ G^[25] w128421 := (w252694 24 w128421 _ _ s s).2.2.2.2.2
      have w420049 : m₁ ≤ G^[1] w128421 := hmono 1 1 m w128421 le_rfl hmb
      have s' := (w252694 1 w128421 _ _ w420049 (hdb 1)).1
      have w697988 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] w128421 :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 w128421).symm.le
      have t1 := (w252694 25 w128421 _ _ (hdb 25) w331812).1
      have t2 := (w252694 26 w128421 _ _ t1 (w697988.trans (hle 22 26 w128421 (by norm_num)))).1
      have w823203 := (w252694 27 w128421 _ _ (w047994.trans (hle 24 27 w128421 (by norm_num))) t2).2.1
      exact w823203.trans (hle 28 90 w128421 (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [w948971]; exact_mod_cast w873529
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [w948971, w424785, w511140, w257869]; exact_mod_cast w562036
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left w708344 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 w117785
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg w579870 w450995) (sub_nonneg.2 hD1)
          have w759487 : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [w759487]; linarith
        have w694113 : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have w033666 : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end w387988.w430892.w870462
