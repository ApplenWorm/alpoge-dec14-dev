import P.M27638

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset Complex Filter Topology w581521.L
open w240050 (w151962)
open w933418 (v083616 v088177)
open w397618 (w340002 w534253 w057085)
variable {D : w063846} {K : w151962 D} {μ : w018474 K} {n N : ℕ} {c c' : v405338 μ n} {A A' F : Type} [CommRing A] [CommRing A'] [CommRing F]
  {P : w544874 A N n} {P' : w544874 A' N n} {𝓔 w680863 : Matrix (Fin N) (Fin D.n) μ.M}

theorem w422699 {φ : A →+* μ.M} (re : Real c P φ 𝓔) {α : w427199 D.n ℚ} (h : D.Hom D α) (u : IsUnit (v083616 α).det) {π} (p : μ.w209100 α π) :
    Real (pull c u p) P ((π : μ.M →+* μ.M).comp φ) (𝓔.map π * (v083616 α).map (algebraMap ℂ μ.M)) := by
  obtain ⟨Y, e⟩ := v453422 re.lie.1
  have l : ∀ x, (v083616 α).map (algebraMap ℂ μ.M) * ad D.L μ.M x = ad D.L μ.M ((v083616 α).map (algebraMap ℂ μ.M) *ᵥ x) *
      (v083616 α).map (algebraMap ℂ μ.M) := by
    have := w410337 h.1 ((algebraMap ℂ μ.M).comp (Rat.castHom ℂ))
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this
  refine ⟨fun b => ⟨congrArg π (re.co b).1, fun a => (congrArg π ((re.co b).2.1 a)).trans (w774783 _ _).symm, ?_, ?_⟩,
    w962307 (X := (v083616 α)⁻¹.map (algebraMap ℂ μ.M) * Y.map π) ?_, fun x => ?_⟩
  · rw [w831363, ← (re.co b).2.2.1, ← vecMul_vecMul]
    exact congrArg (· ᵥ* _) (funext fun k => ((π : μ.M →+* μ.M).map_vecMul _ _ k).symm)
  · refine (w130238 (((pull c u p).δ b).restrictScalars ℤ) _ _).trans ?_
    rw [show ((v083616 α).map (algebraMap ℂ μ.M)).map (((pull c u p).δ b).restrictScalars ℤ) = 0 from Matrix.ext fun _ _ =>
      ((pull c u p).δ b).map_algebraMap _, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc]
    exact congrArg (· * _) ((Matrix.ext fun _ _ => w774783 _ _ : _ = (𝓔.map (c.δ b)).map π).trans
      ((congrArg (·.map π) (re.co b).2.2.2).trans Matrix.map_mul))
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Y.map π), ← Matrix.map_mul, mul_nonsing_inv _ u,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  · have := w410337 re.lie.2 (π : μ.M →+* μ.M) ((v083616 α).map (algebraMap ℂ μ.M) *ᵥ x)
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    rw [Matrix.mul_assoc, l, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mulVec_mulVec]
    exact congrArg (· * _) this

theorem w789814 (j : Fin n) (r : w295602 D.n μ.M) : c'.δ j ∘ r = ∑ i, c'.δ j (c.t i) • c.δ i ∘ r :=
  funext fun k => by rw [Finset.sum_apply]; exact w303268 c c' j _
theorem w263722 (b : Fin n) : c'.row [] b = ∑ i, c.δ i (c'.t b) • c.row [] i :=
  funext fun k => by rw [Finset.sum_apply]; exact (c.ch _ _).trans (sum_congr rfl fun _ _ => mul_comm _ _)
variable {ψ : F →+* μ.M} {φ : A →+* F} {φ' : A' →+* F}
theorem w598098 (w594483 : P'.v364617) (re : Real c P (ψ.comp φ) 𝓔) (w283692 : Real c' P' (ψ.comp φ') w680863)
    (s : ∀ i f, c.δ i (ψ f) ∈ ψ.range) (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e : w427199 N F, w680863 = e.map ψ * 𝓔 := by
  let U : AddSubmonoid (w295602 D.n μ.M) := ⟨⟨{r | ∃ e : w295602 N F, r = (ψ ∘ e) ᵥ* 𝓔}, by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', (add_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_add ψ _ _).symm))⟩⟩,
    0, (zero_vecMul _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_zero ψ).symm))⟩
  have w942729 : ∀ a ∈ ψ.range, ∀ r ∈ U, a • r ∈ U := by
    rintro _ ⟨a, rfl⟩ _ ⟨e, rfl⟩
    exact ⟨a • e, (smul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun i => (map_mul ψ _ _).symm))⟩
  choose e he using w956104 w594483 w283692 U (fun a => w942729 _ ⟨_, rfl⟩) fun w b => by
    induction w with
    | nil => exact w263722 (c := c) b ▸ U.sum_mem fun i _ => w942729 _ ((w283692.co b).1 ▸ s i _) _ ⟨φ ∘ P.l i, (re.co i).2.2.1.symm⟩
    | cons j w ih =>
      refine (congrArg (· ∈ U) (w789814 (c := c) j _)).mpr (U.sum_mem fun i _ => w942729 _ ((re.co i).1 ▸ s' j _) _ ?_)
      obtain ⟨e, he⟩ := ih
      choose f hf using fun k => s i (e k)
      refine (congrArg (· ∈ U) ((congrArg (c.δ i ∘ ·) he).trans (w705048 ((c.δ i).restrictScalars ℤ) _ 𝓔))).mpr
        (U.add_mem ⟨f, congrArg (· ᵥ* 𝓔) (funext hf).symm⟩ ⟨e ᵥ* (P.Γ i).map φ, (congrArg _ (re.co i).2.2.2).trans ?_⟩)
      exact (vecMul_vecMul _ _ _).symm.trans (congrArg (· ᵥ* 𝓔) (funext fun k => (ψ.map_vecMul _ _ k).symm))
  exact ⟨of e, Matrix.ext fun i => congrFun (he i)⟩

theorem v207258 (w109143 : w581521.N.w781405) (w636601 : w078078) (inj : Function.Injective ψ) (ok : P.v364617) (w594483 : P'.v364617) (re : Real c P (ψ.comp φ) 𝓔)
    (w283692 : Real c' P' (ψ.comp φ') w680863) {d : Fin n → Derivation ℤ F F} (s : ∀ i f, ψ (d i f) = c.δ i (ψ f))
    (s' : ∀ i f, c'.δ i (ψ f) ∈ ψ.range) : ∃ e, P.v838904 φ P' φ' d e ∧ w680863 = e.map ψ * 𝓔 := by
  obtain ⟨e, he⟩ := w598098 w594483 re w283692 (fun i f => ⟨_, s i f⟩) s'
  obtain ⟨e', w681963⟩ := w598098 ok w283692 re s' fun i f => ⟨_, s i f⟩
  obtain ⟨Y, hY⟩ := v453422 re.lie.1
  obtain ⟨Y', hY'⟩ := v453422 w283692.lie.1
  have t : ∀ i b, ψ (d i (φ' (P'.t b))) = c.δ i (c'.t b) := fun i b => (s i _).trans (congrArg _ (w283692.co b).1)
  have am : ∀ x, (P.ad φ x).map ψ = P.ad (ψ.comp φ) (ψ ∘ x) := w100215 ψ _
  have am' : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := w100215 ψ _
  have w445233 : ∀ x, w680863 *ᵥ Y *ᵥ (ψ ∘ x) = ψ ∘ (e *ᵥ x) := fun x => by
    rw [mulVec_mulVec, he, Matrix.mul_assoc, hY, mul_one, w101144]
  have m768693 : ∀ {ι κ : Type} {S T : Matrix ι κ F}, S.map ψ = T.map ψ → S = T := fun h => map_injective inj h
  refine ⟨e, ⟨fun i => ⟨fun a => inj ((s i _).trans ((re.co i).2.1 a).symm), fun a => inj ?_⟩, ⟨.of_mul_eq_one e'
    (m768693 (v745273 hY' ?_)), fun x => m768693 (v745273 hY ?_)⟩, inj.comp_left ?_, fun i => m768693 (v745273 hY ?_),
    m768693 (v745273 hY (Matrix.ext fun b => congrFun ?_))⟩, he⟩
  · rw [s, w303268 c' c, map_sum]
    exact sum_congr rfl fun j _ => ((map_mul _ _ _).trans (congrArg₂ _ (t i j) ((w283692.co j).2.1 a))).symm
  · rw [Matrix.map_mul, Matrix.mul_assoc, ← w681963, ← he, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · have := re.lie.2 (Y *ᵥ (ψ ∘ x))
    rw [mulVec_mulVec, hY, one_mulVec] at this
    rw [Matrix.map_mul, Matrix.map_mul, am, am', Matrix.mul_assoc, Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, ← he, w283692.lie.2, w445233]
  · obtain ⟨a0, a1⟩ := w497929 ok re hY
    obtain ⟨w277002, w747348⟩ := w497929 w594483 w283692 hY'
    have := w377566 w594483 w283692 ((w956829 c' w109143 w636601 w277002 w747348).2.2 (Y *ᵥ (ψ.comp φ ∘ P.h) - Y' *ᵥ (ψ.comp φ' ∘ P'.h)) fun u b l => by
      rw [dotProduct_sub]
      match u, l with
      | [], _ =>
        rw [w277002, w263722 (c := c) b]
        simp only [sum_dotProduct, smul_dotProduct, a0, smul_zero, sum_const_zero, sub_zero]
      | [i], _ =>
        have q : ∀ j, c.δ j ∘ c'.row [] b = ∑ a, (c.δ a (c'.t b) • c.row [j] a + c.δ j (c.δ a (c'.t b)) • c.row [] a) := fun j =>
          funext fun k => by
            rw [w263722 (c := c) b, Function.comp_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
            exact sum_congr rfl fun a _ => ((c.δ j).leibniz _ _).trans (congrArg _ (mul_comm _ _))
        rw [w747348, show c'.row [i] b = _ from w789814 (c := c) i (c'.row [] b)]
        simp only [q, sum_dotProduct, smul_dotProduct, add_dotProduct, a0, a1, smul_eq_mul, mul_zero, add_zero, mul_ite, mul_neg,
          mul_one, sum_ite_eq, mem_univ, if_true, sum_neg_distrib, ← w303268 c c', c'.dt]
        split_ifs <;> simp)
    rw [mulVec_mulVec, w283692.lie.2, ← mulVec_mulVec, mulVec_sub w680863, mulVec_mulVec _ w680863 Y', hY', one_mulVec,
      show w680863 *ᵥ Y *ᵥ (ψ.comp φ ∘ P.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) from w445233 (φ ∘ P.h)] at this
    have q : ψ ∘ (e *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = ψ ∘ (e *ᵥ (φ ∘ P.h)) - ψ.comp φ' ∘ P'.h := funext fun i => map_sub ψ _ _
    beta_reduce
    rw [w101144, am', q]
    exact this
  · have a := w130238 ((c.δ i).restrictScalars ℤ) (e.map ψ) 𝓔
    rw [← he, show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (re.co i).2.2.2] at a
    rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he,
      show (e.map (d i)).map ψ = (e.map ψ).map ((c.δ i).restrictScalars ℤ) from Matrix.ext fun _ _ => s i _,
      show (P'.v748064 φ' (d i)).map ψ = ∑ j, c.δ i (c'.t j) • (P'.Γ j).map (ψ.comp φ') from Matrix.ext fun _ _ => by
        simp [w544874.v748064, Matrix.sum_apply, t], Matrix.sum_mul]
    simp only [Matrix.smul_mul, fun j => (w283692.co j).2.2.2.symm]
    exact a.symm.trans (Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact w303268 c' c i _)
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← he]
    exact (w283692.co b).2.2.1.trans ((w263722 (c := c) b).trans ((sum_congr rfl fun i _ =>
      congrArg₂ _ (t i b).symm (re.co i).2.2.1.symm).trans (vecMul_eq_sum _ _).symm))

theorem w212521 {T : w534253} (va : w026662) {g : T.G} {π} (p : w497977 g π) : Function.Surjective π := fun f =>
  let ⟨π', q, _⟩ := (va T).2.1 g⁻¹
  ⟨π' f, T.φ.injective (by
    obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective T.R (T.φ f)
    rw [p, q, ← e, map_div₀, map_div₀, w584038, w584038, w584038, w584038]
    simp [← AlgEquiv.mul_apply, ← map_mul])⟩

theorem w815056 (w109143 : w581521.N.w781405) (va : w026662) (w636601 : w078078) : w804156 :=
    fun T D o m K μ ψ N n a a' c c' A A' P P' 𝓔 w680863 g π π' _ ok w594483 _ _ s re w283692 p p' e => by
  obtain ⟨_, -, h, -⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  have := w422699 w283692 h (w653165 g) p'
  rw [show RingHom.comp _ _ = ψ.comp (π.comp A'.subtype) from RingHom.ext fun f => (e f).symm] at this
  exact v207258 w109143 w636601 ψ.injective ok w594483 re this (fun i f => (s i f).1) fun i => (w212521 va p).forall.2 fun f =>
    ⟨π (a'.d i f), by rw [e, e, (s i f).2]; exact (w774783 _ _).symm⟩

theorem w638031 {φ : A' →+* μ.M} {ι : A →+* A'} {𝒬} (up : P.w938593 ι 𝒬 P') (re : Real c P' φ 𝓔) : Real c P (φ.comp ι) 𝓔 :=
  let ⟨_, w780697, w991243, _, w801816⟩ := up
  ⟨fun b => ⟨(congrArg φ (w801816 b).1).symm.trans (re.co b).1, fun a => (congrArg φ ((w801816 b).2.2 a)).symm.trans ((re.co b).2.1 _),
    (w780697 ▸ (re.co b).2.2.1 :), ((w801816 b).2.1 ▸ (re.co b).2.2.2 :)⟩, re.lie.1, fun x => (re.lie.2 x).trans (by
      simp only [w544874.ad, w991243]; rfl)⟩
theorem w058676 {φ : A →+* μ.M} (ok : P.v364617) (re : Real c P φ 𝓔) {π : μ.M →+* μ.M} {G : w427199 D.n μ.M} (fx : ∀ f, π (φ f) = φ f)
    (h : ∀ w b, (π ∘ c.row w b) ᵥ* G = c.row w b) : 𝓔.map π * G = 𝓔 := Matrix.ext fun i => congrFun (w956104 ok re
  ⟨⟨{r | (π ∘ r) ᵥ* G = r}, fun {r r'} (a : _ = _) (b : _ = _) => show _ = _ by
    rw [show π ∘ (r + r') = π ∘ r + π ∘ r' from funext fun _ => map_add π _ _, add_vecMul, a, b]⟩, show _ = _ by
      rw [show π ∘ (0 : w295602 D.n μ.M) = 0 from funext fun _ => map_zero π, zero_vecMul]⟩ (fun f r (a : _ = _) => show _ = _ by
        rw [show π ∘ (φ f • r) = φ f • π ∘ r from funext fun _ => by simp [fx], smul_vecMul, a]) h i)
theorem w884072 {s : v088177} {P : w544874 A s.N n} {ε : A →+* A'} {g} (h : w452882 P ε g) (σ : A' →+* F) : w452882 P (σ.comp ε) (g.map σ) :=
  ⟨h.1.map σ.mapMatrix, fun x => by
    have := w410337 h.2.1 σ x
    simp only [Matrix.map_map, Function.comp_def, map_intCast] at this
    exact this, by
    have := congrArg (·.map σ) h.2.2
    simp only [Matrix.map_mul, w544874.ad, w100215, w526196] at this
    exact this⟩

theorem v918804 (a2 : w810138.F.w410957) (w059456 : w581521.F.w406020) (va : w026662) (w398810 : w370804) (w636601 : w078078) (nn : w260610) (fr : w640954) : w589770 :=
    fun D s l H ν 𝒬 E₀ sh w296653 T o m K μ ψ a c x L P 𝓔 w265582 w510753 w273546 hL ok re => by
  have r := w510753 x w273546
  have hy := r.1
  obtain ⟨⟨w315330, w136914⟩, ⟨𝒟, w399631⟩, -⟩ := sh.inv
  replace w136914 := fun g => (w136914 ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 w315330.factorial_ne_zero)⟩ g).1
  obtain ⟨X, hX⟩ := v453422 w296653.2.1.1
  obtain ⟨S, hS⟩ := w398810 _ _ L P ∅ ok
  have pt : ∀ y, c.w799124 y → (∀ f : S, ψ f.1 ∈ μ.O y) → IsUnit (𝓔 * X.map (algebraMap ℂ μ.M)).det ∧ ∀ Q ∈ 𝒬, ∀ j, ∃ z,
      w820043 μ y ((w582664 (Int.castRingHom _) (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ Q).coeff j) z ∧ (D.w296332 y → IsAlgebraic ℚ z) := fun y r h => by
    obtain ⟨η, e⟩ := (μ.hom y r.1).1
    let B := (μ.O y).toSubring.comap (ψ.comp L.subtype)
    obtain ⟨P₁, w548815, up⟩ := hS B B.subtype Subtype.val_injective (fun f p => ⟨⟨f, h ⟨f, p⟩⟩, rfl⟩) fun i f =>
      ⟨⟨_, (congrArg (· ∈ μ.O y) ((re.co i).2.1 f)).mpr ((r.2 i).2 _ f.2)⟩, rfl⟩
    obtain ⟨ε, hε⟩ : ∃ ε : B →+* ℂ, ∀ f, μ.val y (ψ f.1) = ε f :=
      ⟨η.toRingHom.comp (((ψ.comp L.subtype).comp B.subtype).codRestrict (μ.O y) fun f => f.2), fun f => (e ⟨_, f.2⟩).symm⟩
    obtain ⟨p, ⟨g, k, m, gi, q⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh w296653 K μ c B P₁ _ 𝓔 y ε w548815 (w638031 up re) r fun f => ⟨f.2, hε f⟩
    have q' : g * (𝓔.map (μ.val y) * X) = k := by rw [← Matrix.mul_assoc, q, Matrix.mul_assoc, hX, mul_one]
    have d := right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne (q' ▸ ((isUnit_iff_isUnit_det _).1 ((w136914 k).1 m).1.1).ne_zero))
    obtain ⟨u, w⟩ := (w445168.mul r.1 (S' := 𝓔.map (μ.val y)) (fun i j => ⟨p i j, rfl⟩) (.const r.1 X)).v308409 r.1 d
    obtain ⟨W, w247127, w187560⟩ := lift r.1 w e
    refine ⟨u, fun Q a j => ⟨(w582664 (Int.castRingHom ℂ) g Q).coeff j, ?_, fun cm => ?_⟩⟩
    · rw [← mul_nonsing_inv_cancel_right _ g d.isUnit, q', w759329, ((w136914 k).1 m).2 Q a, w092143, ← w247127, ← w187560,
        RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
        RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← w388901, ← w388901, MvPolynomial.coeff_map,
        MvPolynomial.coeff_map]
      exact ⟨Subtype.property _, (e _).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge r.1
    have w130284 : Countable w340002.toSubfield :=
      ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ w340002) => mem_algebraicClosure_iff.1 a).to_subtype
    have b : _ ∈ algebraicClosure w340002 ℂ := mem_algebraicClosure_iff.2 ((a2 _ w130284).2.1 ((w582664 (Int.castRingHom ℂ) g Q).coeff j)
      ((𝒟.finite_toSet.image fun δ => (w582664 (Int.castRingHom ℂ) (v083616 δ * g) Q).coeff j).countable.mono (by
        rintro _ ⟨σ, f, rfl⟩
        have g' := w884072 gi σ.toRingHom
        rw [show σ.toRingHom.comp ε = ε from RingHom.ext fun b => f _ (mem_algebraicClosure_iff.2
          (w265582.cm x cm _ _ ((w265582.val _ _ _).2 ⟨b.2, hε b⟩)))] at g'
        have u := (isUnit_iff_isUnit_det _).1 gi.1
        obtain ⟨δ, p, k, m, t⟩ := w399631 (g.map σ.toRingHom * g⁻¹) ⟨g'.1.mul (isUnit_nonsing_inv_iff.2 gi.1), fun z => by
          obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 gi.1 z
          refine gi.1.mul_right_cancel ?_
          rw [← sh.w739279.1, mul_assoc _ _ g, ← gi.2.1, mulVec_mulVec, mul_assoc _ _ g, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
            g'.2.1]⟩
        refine ⟨δ, p, Eq.trans (congrArg (fun x : MvPolynomial (Fin s.N) ℂ => x.coeff j) ?_)
          (MvPolynomial.coeff_map σ.toRingHom (w582664 (Int.castRingHom ℂ) g Q) j)⟩
        rw [w388901, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom ℂ), ← nonsing_inv_mul_cancel_right _ (g.map _) u, t,
          mul_assoc, w759329 _ k, ((w136914 k).1 m).2 Q a, w092143])))
    rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at b
    obtain ⟨z, b⟩ := b
    exact b ▸ mem_algebraicClosure_iff.1 z.2
  have lm := w839043 w265582 hL
  obtain ⟨u, p0⟩ := pt _ r fun f => lm f
  have nb := ((w309294 r).and (w926634 hy fun f : S => lm f)).mono fun y h => (pt y h.1 h.2).2
  have w223984 := (Matrix.mul_assoc _ _ _).symm.trans (mul_nonsing_inv _ u)
  have w : (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ * 𝓔 = E₀.map (algebraMap ℂ μ.M) := by
    refine (congrArg _ (ext_of_mulVec_single fun j => ?_)).trans (Matrix.nonsing_inv_mul_cancel_left _ _ u)
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← mulVec_mulVec]
    refine w377566 ok re fun w b => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (Eq.trans (congrArg _ (funext fun i => ?_))
      ((w636601 D K μ _ c).1 (Pi.single j 1 - (X * E₀) *ᵥ Pi.single j 1) ((w296653.2.1.2.2.1 _).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hX, Matrix.one_mul, sub_self])) w b)))
    simp only [mulVec_single_one, Function.comp_apply, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite (algebraMap ℂ μ.M),
      map_one, map_zero]
    rfl
  generalize (𝓔 * X.map (algebraMap ℂ μ.M))⁻¹ = W at p0 nb w223984 w
  suffices ∀ Q ∈ 𝒬, ∃ τ, MvPolynomial.map (ψ.comp L.subtype) τ = w582664 (Int.castRingHom _) W Q by
    choose! τ h using this
    exact ⟨τ, fun Q a => by rw [← w092143, h Q a, ← w759329, w]⟩
  refine fun Q q => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => ?_
  obtain ⟨j, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
  obtain ⟨k, z, g, f, li, ⟨i, w586492⟩, h⟩ := v891008 w265582 hL (fun _ : Unit => (w582664 (Int.castRingHom _) W Q).coeff j) fun _ =>
    ⟨(p0 Q q j).choose_spec.1.1, fun γ p π t => (MvPolynomial.coeff_map (π : μ.M →+* μ.M) (w582664 (Int.castRingHom _) W Q) j).symm.trans
      (congrArg (fun x : MvPolynomial (Fin s.N) μ.M => x.coeff j) (by
      have fx := fun f : L => w186416 w265582 va p t ((hL _).1 f.2).choose_spec
      obtain ⟨β, w747348, w583709⟩ := w265582.w499190 γ p
      have e : 𝓔.map (π : μ.M →+* μ.M) * (v083616 (o.mat γ)).map (algebraMap ℂ μ.M) = 𝓔 := w058676 ok re fx
        (w435883 (w653165 γ) t fun b => (re.co b).1 ▸ fx _)
      have e' : W.map (π : μ.M →+* μ.M) * 𝓔 = (E₀ * w964983.v930430 D β).map (algebraMap ℂ μ.M) := by
        rw [← e, ← Matrix.mul_assoc, ← Matrix.map_mul, w, w583709, Matrix.map_mul]
        exact congrArg₂ _ (Matrix.ext fun _ _ => π.commutes _) (Matrix.ext fun _ _ => congrArg (algebraMap ℂ μ.M) (Rat.cast_intCast _))
      have n := congrArg (MvPolynomial.map (algebraMap ℂ μ.M)) (nn D s l H ν 𝒬 E₀ sh w296653 β w747348 Q q)
      rw [w388901, w388901, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← e', ← w] at n
      rw [w388901, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← mul_one (W.map _), ← w223984, ← Matrix.mul_assoc, w759329, n,
        ← w759329, Matrix.mul_assoc, w223984, mul_one]))⟩
  replace nb := nb.mono fun y h => h Q q j
  generalize (w582664 (Int.castRingHom _) W Q).coeff j = t at h nb
  have e : t * ψ (g i) + -ψ (f i ()) = 0 := ((μ.hom _ hy).2.2.2 _ (add_mem (mul_mem (nb.self_of_nhdsWithin hy).choose_spec.1.1
    (lm _)) (neg_mem (lm _)))).2.2.2.2.1 (v434556 w059456 (by
      filter_upwards [nb, w926634 hy fun i => lm (g i), w926634 hy fun i => lm (f i ()), self_mem_nhdsWithin] with y ⟨v, t1, t2⟩ p p' m
      have ev := fun i => (t1.mul m ⟨p i, rfl⟩).add m (w820043.v480196 m ⟨p' i, rfl⟩)
      refine ⟨w364621 K.tow122178 m ((μ.hom y m).2.2.2 _ (ev i).1).2.2.2.1, fun cm => (ev i).2.trans ?_⟩
      obtain ⟨x, rfl⟩ := o.im.1.ge m
      have al := fun g (p : ψ g ∈ μ.O (o.pr x)) => mem_algebraicClosure_iff.2 (w265582.cm x cm g _ ((w265582.val _ _ _).2 ⟨p, rfl⟩))
      refine congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨_, add_mem (mul_mem
        (mem_algebraicClosure_iff.2 (t2 cm)) (al _ (p i))) (neg_mem (al _ (p' i)))⟩) ((sum_congr rfl fun i _ => mul_comm _ _).trans
          ((w820043.v078602 m (fun i => (ev i).smul m (z i)) univ).2.symm.trans ?_)) i)
      simp only [smul_add, smul_neg, sum_add_distrib, sum_neg_distrib, ← mul_smul_comm, ← mul_sum, h (), add_neg_cancel]
      exact (w820043.v665726 m).2))
  exact ⟨f i () * ⟨_, w996258 w265582 hL va _ w586492⟩, ((map_mul ψ _ _).trans (congrArg _ (map_inv₀ ψ _))).trans
    (by rw [← add_neg_eq_zero.1 e, mul_inv_cancel_right₀ fun z : ψ (g i) = 0 => w586492 (by rw [z]; exact (w820043.v665726 hy).2)])⟩

end w581521.w704916.P
