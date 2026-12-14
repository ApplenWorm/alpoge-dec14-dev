module
public import P.M37426
import P.M69953
import P.M06258

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory NumberField Module MvPolynomial w596018
open w439130.V.w618655 w439130.V.w618655.w450958

private theorem w465852 {σ F : Type} [Finite σ] [Field F]
    {g : MvPolynomial σ ℤ} {n : ℕ} (hg : g.IsHomogeneous n) (c : F) (y : σ → F) :
    aeval (c • y) g = c ^ n * aeval y g := by
  have := Fintype.ofFinite σ
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ i, e i = n := by
    rw [← hg (mem_support_iff.mp he), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w865752 (P : w351061.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) {c : F} (hc : c ≠ 0) :
    P.w372658 (c • y) = P.w372658 y := by
  unfold w351061.Pair.w372658
  congr 1
  refine finsum_congr fun v => ?_
  have w573381 : (0 : WithZero (Multiplicative ℤ)) < v.valuation F c :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
  have key : (∀ j, ∃ b, v.valuation F (aeval (c • y) (P.g j)) <
      v.valuation F ((c • y) b) ^ P.deg j) ↔
      (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine forall_congr' fun j => exists_congr fun b => ?_
    rw [w465852 (P.homogeneous j), Pi.smul_apply, smul_eq_mul, map_mul,
      map_mul, map_pow, mul_pow]
    exact mul_lt_mul_iff_right₀ (pow_pos w573381 _)
  rw [key]

private theorem w185987 {k : Type} [Field k] (V : w596018 k)
    (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra]
  simp only [const]
  have h := V.X.presheaf.germ_stalkSpecializes_apply (U := ⊤) (y := x) trivial
    ((genericPoint_spec V.X).specializes trivial)
    (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom c)
  exact h.trans rfl

private theorem w360072 {σ A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (c : σ → A)
    (f : MvPolynomial σ ℤ) : aeval (fun j => ρ (c j)) f = ρ (aeval c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

private theorem w864752 {g g' : ℕ} {P : w351061.Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : g ≤ g') (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w968506 h (hP.2.2.1 b),
    fun j => w586498 h (hP.2.2.2 j)⟩

private theorem w988333 {k : Type} [Field k] [NumberField k]
    (V : w596018 k) (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.w335257 θ (w667799 i) = V.coord i / V.coord 0 := by
  have e1 : (2 * i.val) / 2 = i.val := by omega
  have e2 : (2 * i.val) % 2 = 0 := by omega
  simp [w335257, w741981, w667799, e1, e2]

private theorem w827195 {k : Type} [Field k] [NumberField k]
    (V : w596018 k) (θ : 𝓞 k) :
    V.w335257 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [w335257, w741981, div_self (V.w979042 0)]


private theorem w612744 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : 4 * (g + 1) ^ 2 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num
  · calc 4 * (g + 1) ^ 2 ≤ (g + 2) ^ 3 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w961171 {k : Type} [Field k] [NumberField k] {V : w596018 k}
    {F : Type} [Field F] [Algebra k F] (θ : 𝓞 k) (P : V.v294081 F) {y : Fin (V.M + 1) → F}
    (hy : w223183 P V.coord y) (hy0 : y 0 ≠ 0) :
    ∃ c : Fin (2 * V.M + 1 + 1) → V.X.presheaf.stalk P.pt,
      (∀ j, algebraMap _ V.K (c j) = V.w335257 θ j) ∧
      ∀ j, P.iso ((V.X.residue P.pt).hom (c j)) = (y 0)⁻¹ * w741981 V.M θ y j := by
  obtain ⟨w, b, hw, hb, -, hyb⟩ := hy
  have hunit : IsUnit (b 0) := by
    by_contra h
    apply hy0
    rw [hyb 0]
    have : (V.X.residue P.pt).hom (b 0) = 0 :=
      (IsLocalRing.residue_eq_zero_iff (b 0)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    rw [this, map_zero]
  have w055743 : algebraMap _ V.K (b 0) ≠ 0 := (hunit.map _).ne_zero
  have w502249 : ∀ i, V.coord i / V.coord 0 =
      algebraMap _ V.K (b i) / algebraMap _ V.K (b 0) := by
    intro i; rw [hb i, hb 0, smul_eq_mul, smul_eq_mul, mul_div_mul_right _ _ hw]
  refine ⟨fun j => b ⟨j / 2, by have := j.isLt; omega⟩ * ↑hunit.unit⁻¹ *
      V.X.presheaf.germ ⊤ P.pt trivial (V.const (θ : k)) ^ (j.val % 2), fun j => ?_, fun j => ?_⟩
  · simp only [map_mul, map_pow, w185987, w335257, w741981, w502249, map_units_inv,
      IsUnit.unit_spec]
    rw [div_eq_mul_inv]
  · have hρ : ∀ s, P.iso ((V.X.residue P.pt).hom s) =
        (P.iso.toRingHom.comp (V.X.residue P.pt).hom) s := fun s => rfl
    rw [hρ, map_mul, map_mul, map_pow, map_units_inv, IsUnit.unit_spec, ← hρ, ← hρ, ← hρ,
      P.w124410, ← hyb, ← hyb, w741981]
    ring


private theorem w843664 (w365541 : w179014) (hoff : w961652)
    (w463900 : w089030) {G : ℕ → ℕ} (hG : w767388 G) (w947525 : v074912.v602443 G)
    (hgen : w634834 G) (hcomp : w926538 G) (g : ℕ) {k : Type} [Field k]
    [NumberField k] {V : w596018 k} {D : V.X.IdealSheafData} (d : V.w001041 D)
    (T : Fin V.dim → Fin (V.M + 1)) {a N : ℕ} {ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]}
    (hD : w628910 D) (hω : ∀ i, V.w670745 D a (ω i)) (ha : a ≤ g)
    (w240261 : w354503 g d T ω)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (hP : P.pt ∉ D.support)
    {y : Fin (V.M + 1) → F} {z : Fin (N + 1) → F} (hy : w223183 P V.coord y)
    (hz : w223183 P ω z) (hy0 : y 0 ≠ 0) :
    ∃ (f : Fin (N + 1) → V.K) (p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
      (q : V.K) (y' : Fin (2 * V.M + 1 + 1) → F),
      w056610.w906782 (G g) d.v399641 (fun l => w667799 (T l)) 1 a f ∧
      (∀ i, d.v399641.w248041 1 a (f i)) ∧ (∀ i, v992012 (G g) (p i)) ∧
      (∀ i, q * f i = aeval d.v399641.x (p i)) ∧ w440010 d.v399641.x y' ∧
      (y' ∘ fun l => w667799 (T l)) = (fun l => y (T l) / y 0) ∧
      (w536890 (G (G g)) (fun l => y (T l) / y 0) ∨
        Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z) ∧
      d.v399641.w372658 y' = d.v399641.w372658 (w741981 V.M d.θ y) ∧
      Height.logHeight y' = Height.logHeight (w741981 V.M d.θ y) ∧
      (finrank ℚ k : ℝ) * d.v399641.w372658 (w741981 V.M d.θ y) ≤
        V.w371612 D y + G (G (g + 1)) ∧
      Height.logHeight (w741981 V.M d.θ y) ≤
        Height.logHeight y + G (G (g + 1)) * finrank k F ∧
      finrank ℚ k ≤ G (g + 1) ∧ |discr k| ≤ G (G (g + 1)) := by
  classical
  have w839725 : 4 * (g + 1) ^ 2 ≤ G g := w612744 hG g
  have w762611 : N + 1 ≤ g := w240261.2.1
  have hM : 2 * V.M + 1 + d.r ≤ g := w240261.1.1
  have hn : V.dim ≤ g + 1 := by
    have hinj := (w240261.1.2.1.injective).of_comp
    have := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at this
    change V.dim ≤ 2 * V.M + 1 + 1 at this
    omega
  set x := V.w335257 d.θ with hx
  obtain ⟨E, hE, w849332⟩ := w365541 k V.K V.dim (w884930 k V) d.w107538
  choose w350057 w125346 w253314 using w240261.2.2
  choose w173738 nb hna hnb w942893 hnab using w125346
  set W := exteriorPower.ιMulti V.K V.dim
    (fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) with hW
  have w040485 : ∀ i, E (ω i) = w350057 i * E W := fun i => by rw [w253314 i, map_smul, smul_eq_mul]
  obtain ⟨w, α, hw, hα, ⟨i₁, hi₁⟩, w242464⟩ := hz
  have w700684 : ω i₁ ≠ 0 := by rw [hα i₁]; exact smul_ne_zero (hi₁.map _).ne_zero hw
  have w330005 : E (ω i₁) ≠ 0 := fun h => w700684 (w849332 (h.trans (map_zero E).symm))
  have w513829 : E W ≠ 0 := fun h => w330005 (by rw [w040485, h, mul_zero])
  have hu : ∀ l, x (w667799 (T l)) ≠ 0 := fun l => V.w323021 d.θ d.w633198 _
  have w065034 : d.v399641.w965591 (d.v399641.x ∘ fun l => w667799 (T l)) =
      (∏ l, x (w667799 (T l)))⁻¹ * E W := by
    rw [hW, hE, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    change (Matrix.of fun i j => d.w107538 j (x (w667799 (T i))) / x (w667799 (T i))).det = _
    congr 1
    ext i j
    simp only [Matrix.of_apply, hx, w988333]
    rw [div_eq_inv_mul]
  set q := (∏ i, aeval x (nb i)) / E W with w072005
  have w190203 : q ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w942893 i) w513829
  set p : Fin (N + 1) → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ :=
    fun i => w173738 i * ∏ j ∈ Finset.univ.erase i, nb j with w218842
  have hq : ∀ i, q * E (ω i) = aeval x (p i) := by
    intro i
    have h1 : q * (w350057 i * E W) = (∏ j, aeval x (nb j)) * w350057 i := by
      rw [w072005]; field_simp
    rw [w040485, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), w218842]
    simp only [map_mul, map_prod]
    rw [← hnab i]
    ring
  have hp : ∀ i, v992012 (G g) (p i) := by
    intro i
    refine w586498 ?_ (w248387 (hna i) (w524220 _ nb fun j _ => hnb j))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
    have : N * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have w768197 : w056610.w906782 (G g) d.v399641 (fun l => w667799 (T l)) 1 a
      fun i => E (ω i) := by
    refine ⟨w864752 (by nlinarith) w240261.1, by nlinarith, fun i => ?_⟩
    refine ⟨w173738 i * ∏ l, X (w667799 (T l)), nb i,
      w586498 ?_ (w248387 (hna i) (w524220 _ _ fun l _ => w721313 _)),
      w586498 (by nlinarith) (hnb i), w942893 i, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      nlinarith
    · have key : aeval x (nb i) * (E (ω i) / ((∏ l, x (w667799 (T l)))⁻¹ * E W)) =
          aeval x (w173738 i * ∏ l, X (w667799 (T l))) := by
        rw [w040485, map_mul, map_prod]
        simp only [aeval_X]
        rw [← hnab i]
        have w728137 : ∏ l, x (w667799 (T l)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun l _ => hu l
        field_simp
        exact mul_comm _ _
      rw [pow_one, w065034]
      exact key
  have w617340 : ∀ i, d.v399641.w248041 1 a (E (ω i)) := fun i =>
    w463900 k V D hD d E hE a (ω i) (hω i)
  obtain ⟨c, hc, w770969⟩ := w961171 d.θ P hy hy0
  set ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom with hρ
  set y' : Fin (2 * V.M + 1 + 1) → F := fun j => ρ (c j) with w132041
  have hy' : y' = (y 0)⁻¹ • w741981 V.M d.θ y := funext fun j => w770969 j
  have hcx : (fun j => algebraMap _ V.K (c j)) = x := funext hc
  have w000881 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ,
      algebraMap _ V.K (aeval c f) = aeval x f := fun f => by rw [← w360072, hcx]
  have w477194 : ∀ f : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ, aeval x f = 0 →
      aeval y' f = 0 := by
    intro f hf
    have h0 : aeval c f = 0 :=
      IsFractionRing.injective _ V.K (by rw [w000881, map_zero]; exact hf)
    rw [w132041, w360072, h0, map_zero]
  have hspec : w440010 d.v399641.x y' := w477194
  have hyT : (y' ∘ fun l => w667799 (T l)) = fun l => y (T l) / y 0 := by
    funext l
    have e1 : (2 * (T l).val) / 2 = (T l).val := by omega
    have e2 : (2 * (T l).val) % 2 = 0 := by omega
    simp only [Function.comp_apply, hy', Pi.smul_apply, smul_eq_mul, w741981, w667799, e1,
      e2, pow_zero, mul_one]
    rw [div_eq_inv_mul]
  set s := aeval c (p i₁) * ↑hi₁.unit⁻¹ with w039754
  have hα0 : algebraMap _ V.K (α i₁) ≠ 0 := (hi₁.map _).ne_zero
  have hs : algebraMap _ V.K s = q * E w := by
    rw [w039754, map_mul, map_units_inv, IsUnit.unit_spec, w000881, ← hq, hα i₁, map_smul, smul_eq_mul]
    field_simp
  have hps : ∀ i, aeval c (p i) = α i * s := fun i =>
    IsFractionRing.injective _ V.K (by
      rw [w000881, ← hq, map_mul, hs, hα i, map_smul, smul_eq_mul]
      ring)
  have hpz : (fun i => aeval y' (p i)) = ρ s • z := by
    funext i
    rw [w132041, w360072, hps, map_mul, Pi.smul_apply, smul_eq_mul, w242464 i, mul_comm]
    rfl
  let w465394 : w198150 :=
    { K := V.K, τ := Fin V.dim, y := (fun l => x (w667799 (T l))), indep := w240261.1.2.1 }
  have w869464 : w536890 (G (G g)) (fun l => y (T l) / y 0) ∨
      Height.logHeight (fun i => aeval y' (p i)) = Height.logHeight z := by
    by_cases w308160 : ρ s = 0
    · left
      have hp1 : aeval x (p i₁) ≠ 0 := by rw [← hq]; exact mul_ne_zero w190203 w330005
      obtain ⟨H, w152520, w954584, hHs⟩ := w947525.2.2.2.2.2.2.2.2.1 w465394 (G g) (Fin (2 * V.M + 1 + 1)) x
        (fun l => w667799 (T l)) (p i₁) rfl
        (fun l => w968506 (by nlinarith) (w240261.1.2.2.1 l)) (hp i₁) hp1
      refine ⟨H, w152520, w954584, ?_⟩
      have h0 : aeval y' (p i₁) = 0 := by
        have := congrFun hpz i₁
        rw [Pi.smul_apply, w308160, zero_smul] at this
        exact this
      rw [← hyT]
      exact hHs F y' w477194 h0
    · right
      rw [hpz, Height.logHeight_smul_eq_logHeight _ w308160]
  have w145591 : w536890 (G (g + 1)) (fun _ : Unit => algebraMap k V.K (d.θ : k)) := by
    refine w947525.2.2.1 w465394 (g + 1) Unit (fun _ => algebraMap k V.K (d.θ : k))
      ⟨by simp only [w465394, Fintype.card_fin]; omega, by simp only [Fintype.card_unit]; omega,
        fun _ => ?_⟩ ?_
    · rw [← w827195 V d.θ]
      exact w968506 (Nat.le_succ g) (w240261.1.2.2.1 ⟨1, by change 1 < 2 * V.M + 1 + 1; omega⟩)
    · intro hind
      exact hind.transcendental () (Algebra.IsAlgebraic.isAlgebraic (d.θ : k)).algebraMap
  have w826368 : w536890 (G (g + 1)) (fun _ : Unit => (d.θ : k)) := by
    obtain ⟨H, h0, hb, w333658⟩ := w145591
    refine ⟨H, h0, hb, (algebraMap k V.K).injective ?_⟩
    rw [map_zero, ← w360072]
    exact w333658
  obtain ⟨hκ, hdisc, -⟩ := hgen (G (g + 1)) k d.θ d.w633198 d.w743562 w826368
  obtain ⟨hc1, w009678⟩ := hcomp (G (g + 1)) k V D d w826368 F y (hoff k V D F P y hP hy)
    (fun h => hy0 (by rw [h]; rfl))
  refine ⟨fun i => E (ω i), p, q, y', w768197, w617340, hp, hq, hspec, hyT, w869464, ?_, ?_, hc1, w009678,
    hκ, hdisc⟩
  · rw [hy']
    exact w865752 d.v399641 (w741981 V.M d.θ y) (inv_ne_zero hy0)
  · rw [hy', Height.logHeight_smul_eq_logHeight _ (inv_ne_zero hy0)]


private theorem v159485 {G G' : ℕ → ℕ} (w633919 : Lift G G') {g a r κ : ℕ} (ha : a ≤ g)
    (hr : 1 ≤ r) (hκ : κ ≤ G (g + 1)) :
    G (G g + κ * r) ≤ G' (g + r) ∧ G (G g) ≤ G' g ∧ G (G g) ≤ G' (g + r) ∧
      G (G (g + 1)) + (a + 1) * G (G (g + 1)) + κ * G (G g + κ * r) + G (G (g + 1)) ≤
        G' (g + r) := by
  have hG := w633919.1
  have hmono : Monotone G := hG.1
  have hlt : ∀ c, c < G c := fun c =>
    lt_of_lt_of_le (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (c + 2))) (hG.2 c)
  have hsq : ∀ c, (c + 2) ^ 2 ≤ G c := fun c =>
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 c)
  have w571671 : ∀ j i b, G^[i] b ≤ G^[i + j] b := by
    intro j
    induction j with
    | zero => intro i b; rfl
    | succ j ih =>
      intro i b
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact (ih i b).trans (hlt _).le
  have h2 : ∀ c, G (G c) ≤ G' c := fun c => (w571671 97 2 c).trans (w633919.2 c)
  have h4 : ∀ c, G (G (G (G c))) ≤ G' c := fun c => (w571671 95 4 c).trans (w633919.2 c)
  have w911673 : ∀ c, G (G (G (G (G (G c))))) ≤ G' c := fun c => (w571671 93 6 c).trans (w633919.2 c)
  set b := g + r with hb
  set A := G (G b) with hA
  have w075897 : G (g + 1) ≤ G b := hmono (by omega)
  have hc1 : G (G (g + 1)) ≤ A := hmono w075897
  have w203463 : b ≤ A := ((hlt b).trans (hlt (G b))).le
  have w332812 : κ ≤ A := hκ.trans (w075897.trans (hlt (G b)).le)
  have w494572 : G g ≤ A := (hmono (by omega : g ≤ b)).trans (hlt (G b)).le
  have w207605 : r ≤ A := (by omega : r ≤ b).trans w203463
  have w049608 : κ * r ≤ A * A := Nat.mul_le_mul w332812 w207605
  have w427030 : G g + κ * r ≤ G A := by nlinarith [hsq A]
  have w848249 : G (G g + κ * r) ≤ G (G A) := hmono w427030
  have w622996 : A ≤ G (G A) := ((hlt A).trans (hlt (G A))).le
  have w133273 : 2 * (G (G A) + 2) ^ 2 ≤ G (G (G A)) + G (G (G A)) := by
    nlinarith [hsq (G (G A))]
  refine ⟨w848249.trans (h4 b), h2 g, (hmono (hmono (by omega : g ≤ b))).trans (h2 b), ?_⟩
  have t1 : (a + 1) * G (G (g + 1)) ≤ G (G A) * G (G A) :=
    Nat.mul_le_mul ((by omega : a + 1 ≤ b).trans (w203463.trans w622996)) (hc1.trans w622996)
  have t2 : κ * G (G g + κ * r) ≤ G (G A) * G (G A) := Nat.mul_le_mul (w332812.trans w622996) w848249
  have w823203 : G (G (G A)) + G (G (G A)) ≤ G (G (G (G A))) := by
    nlinarith [hsq (G (G (G A)))]
  have w748634 := w911673 b
  nlinarith [hc1.trans w622996]

private theorem w591186 {w134706 w357067 w947202 w525304 w757562 c X ε ε' a κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (w243958 : ε' ≤ ε) (w316566 : ε' ≤ 1) (ha : 0 ≤ a) (hε0 : 0 ≤ ε') (w471291 : 0 ≤ w947202) (hc : 0 ≤ c)
    (htop : w134706 / (κ * r) ≤ ((1 : ℕ) : ℝ) * w525304 + (a + ε') * (w357067 / (κ * r)) + X)
    (htc : κ * w525304 ≤ w757562 + c) (hHs : w357067 ≤ w947202 + c * r) :
    w134706 / r ≤ w757562 + (a + ε) * (w947202 / r) + (κ * X + c + (a + 1) * c) := by
  have e1 : w134706 / r = κ * (w134706 / (κ * r)) := by field_simp
  have e2 : κ * (((1 : ℕ) : ℝ) * w525304 + (a + ε') * (w357067 / (κ * r)) + X) =
      κ * w525304 + (a + ε') * (w357067 / r) + κ * X := by
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left htop hκ.le
  rw [e2, ← e1] at h1
  have h3 : w357067 / r ≤ w947202 / r + c := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]
    linarith
  have w977972 : (a + ε') * (w357067 / r) ≤ (a + ε') * (w947202 / r) + (a + ε') * c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have h4 : (a + ε') * (w947202 / r) ≤ (a + ε) * (w947202 / r) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg w471291 hr.le)
  have h5 : (a + ε') * c ≤ (a + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith


private theorem w861912 {k : Type} [Field k] [NumberField k] {c : ℕ}
    (h : |discr k| ≤ c) : Real.log |(discr k : ℝ)| ≤ c := by
  have hpos : (0 : ℝ) < |(discr k : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero k)
  have hc : |(discr k : ℝ)| ≤ c := by exact_mod_cast h
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem w564298 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  refine Real.log_nonneg ?_
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private theorem w114728 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
  have h : g ≤ G g := (w612744 hG g).trans' (by nlinarith)
  have h' : (g : ℝ) ≤ G g := by exact_mod_cast h
  gcongr

private theorem w478043 {G : ℕ → ℕ} (g : ℕ) : 1 / (((G g : ℕ) : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ _)]

theorem w917334 : w439647 := by
  intro w365541 hoff w463900 G G' w633919 w947525 hgen hcomp
  refine ⟨fun w770440 => ?_, fun w048269 => ?_⟩
  · intro g k _ _ V D d T a N ω hD hω ha w240261 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', w768197, w617340, hp, hq, hspec, hyT, w869464, htc, hHs, hc1, w009678, hκ, hdisc⟩ :=
      w843664 w365541 hoff w463900 w633919.1 w947525 hgen hcomp g d T hD hω ha w240261 P hP hy hz hy0
    have w795580 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have w498617 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨hb1, -, w924906, w604278⟩ := v159485 w633919 ha hr hκ
    rcases w770440 (G g) d.v399641 _ 1 a (N + 1) f p q w768197 w617340 hp hq F y' hspec with hex | hineq
    · left
      have hex' : w536890 (G (G g + finrank ℚ F)) (fun l => y' (w667799 (T l))) := hex
      rw [show (fun l => y' (w667799 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      refine w211533 ?_ hex'
      simp only [w300917]
      rw [← w795580]
      exact hb1
    rcases w869464 with hex | hH
    · exact Or.inl (w211533 w924906 hex)
    right
    have w975289 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.v399641.w372658 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
            ((G (G g + finrank ℚ F) : ℕ) : ℝ)) := hineq
    rw [hH, htc, hHs] at w975289
    have w842912 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast w795580.symm
    rw [w842912] at w975289
    have w137697 := w591186 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast w498617)
      (by exact_mod_cast hr) (w114728 w633919.1 g) (w478043 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      w975289 hc1 w009678
    refine w137697.trans ?_
    have w262360 := w861912 hdisc
    have w119070 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast w604278
    push_cast at w119070
    have w459738 : (0 : ℝ) < finrank ℚ k := by exact_mod_cast w498617
    have hrR : (0 : ℝ) < finrank k F := by exact_mod_cast hr
    have e : (finrank ℚ k : ℝ) * (((1 : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| /
        ((finrank ℚ k : ℝ) * finrank k F))) = Real.log |(discr F : ℝ)| / finrank k F := by
      rw [Nat.cast_one, one_mul]
      field_simp
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [w795580]
    rw [mul_add, e, ← e']
    linarith
  · intro g k _ _ V D d T a N ω hD hω ha w240261 F _ _ _ P hP y z hy hz hy0
    obtain ⟨f, p, q, y', w768197, w617340, hp, hq, hspec, hyT, w869464, htc, hHs, hc1, w009678, hκ, -⟩ :=
      w843664 w365541 hoff w463900 w633919.1 w947525 hgen hcomp g d T hD hω ha w240261 P hP hy hz hy0
    have w795580 : finrank ℚ k * finrank k F = finrank ℚ F := Module.finrank_mul_finrank ℚ k F
    have hr : 1 ≤ finrank k F := Module.finrank_pos
    have w498617 : 0 < finrank ℚ k := Module.finrank_pos
    obtain ⟨-, hb2, -, w604278⟩ := v159485 w633919 ha hr hκ
    rcases w048269 (G g) d.v399641 _ 1 a (N + 1) f p q w768197 w617340 hp hq F y' hspec with hex | hineq
    · left
      have hex' : w536890 (G (G g)) (fun l => y' (w667799 (T l))) := hex
      rw [show (fun l => y' (w667799 (T l))) = fun l => y (T l) / y 0 from hyT] at hex'
      exact w211533 hb2 hex'
    rcases w869464 with hex | hH
    · exact Or.inl (w211533 hb2 hex)
    right
    have w975289 : Height.logHeight (fun i => aeval y' (p i)) / (finrank ℚ F : ℝ) ≤
        ((1 : ℕ) : ℝ) * d.v399641.w372658 y' +
          ((a : ℝ) + 1 / ((G g : ℕ) + 1)) * (Height.logHeight y' / finrank ℚ F) +
          ((G (G g + finrank ℚ F) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := hineq
    rw [hH, htc, hHs] at w975289
    have w842912 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast w795580.symm
    rw [w842912] at w975289
    have w137697 := w591186 (ε := 1 / ((g : ℝ) + 1)) (by exact_mod_cast w498617)
      (by exact_mod_cast hr) (w114728 w633919.1 g) (w478043 g)
      (Nat.cast_nonneg a) (by positivity) (Height.logHeight_nonneg y) (Nat.cast_nonneg _)
      w975289 hc1 w009678
    refine w137697.trans ?_
    have w119070 : ((G (G (g + 1)) + (a + 1) * G (G (g + 1)) +
        finrank ℚ k * G (G g + finrank ℚ k * finrank k F) + G (G (g + 1)) : ℕ) : ℝ) ≤
        G' (g + finrank k F) := by exact_mod_cast w604278
    push_cast at w119070
    have hL := w564298 F
    have e' : ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ) =
        ((G (G g + finrank ℚ F) : ℕ) : ℝ) := by rw [w795580]
    rw [← e'] at w137697 ⊢
    beta_reduce
    set c : ℝ := ((G (G (g + 1)) : ℕ) : ℝ)
    set w753623 : ℝ := ((G (G g + finrank ℚ k * finrank k F) : ℕ) : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have w860779 : 0 ≤ w753623 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hsum : c + (a + 1) * c + (finrank ℚ k : ℝ) * w753623 ≤ G' (g + finrank k F) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hsum
      (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h2 : c + (a + 1) * c ≤ (c + (a + 1) * c) * (1 + Real.log |(discr F : ℝ)|) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith

end w439130.V.w052580
